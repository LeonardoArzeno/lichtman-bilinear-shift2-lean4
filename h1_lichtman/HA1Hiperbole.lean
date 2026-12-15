/-
# Lema A.1 de Lü–Wang–Wu, parte 1: a hipérbole modular com uma congruência extra   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu".
  Primeiro passo: a contagem de pontos da hipérbole x·y ≡ w (mod q) numa caixa, com a condição
  extra y ≡ y₀ (mod s), s | q. É a forma em que a contagem do Lema A.1, para u fixo, aparece.

DEFINIÇÕES
  hipTorc q s w y₀ α₁ β₁ α₂ β₂ = #{(x, y) ∈ ℤ² : ⌈α₁⌉ ≤ x ≤ ⌊β₁⌋, ⌈α₂⌉ ≤ y ≤ ⌊β₂⌋,
                                   y ≡ y₀ (mod s), x·y ≡ w (mod q)}.
  nUnid q s y₀  = #{y < q : mdc(y, q) = 1, y ≡ y₀ (mod s)}.
  Etorc q s L   = 8·s·τ(q)²·√q·(2 log q + 3)²·(1 + L/q)   (τ = número de divisores).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `a1_expansao` : para q ≥ 1, mdc(c, q) = 1 e conjuntos finitos I₁, I₂ ⊆ ℤ,
      #{(x, y) ∈ I₁ × I₂ : x·y ≡ c (mod q)}
        = q⁻² Σ_{a,b<q} (Σ_{x∈I₁} e(ax/q)) (Σ_{y∈I₂} e(by/q)) S(−a, −bc; q)
    (S = soma de Kloosterman).
  * `filtro_PA`, `card_filtro_PA`, `coef_PA`, `norma_coef_PA` : os y ≡ y₀ (mod s) de um intervalo
    formam uma progressão; sua soma exponencial e a cota min(L/s, ‖·‖⁻¹) + 1.
  * `cap_le_cap`, `cap_mod`, `soma_mod`, `soma_cap_mdc`, `soma_cap` : somas das cotas
    `expSumCap` com e sem o peso √mdc(a, q).
  * `conta_unidades` : #{u ∈ (ℤ/q)ˣ : w·u⁻¹ ≡ y₀ (mod s)} = nUnid q s y₀.
  * `soma_B0` : as frequências a = 0, b = j·(q/s) dão |X|·|T|·s·nUnid exatamente.
  * `cota_R1`, `cota_R2` : as demais frequências, pela cota de Kloosterman de Estermann.
  * `hipTorc_cota` : para q ≥ 1, s ≥ 1, s | q, mdc(w, q) = 1, α₁ ≤ β₁, α₂ ≤ β₂, β₁ − α₁ ≤ q:
      |hipTorc − nUnid/q²·(β₁ − α₁)(β₂ − α₂)| ≤ Etorc q s (β₂ − α₂).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * A cota de Estermann para somas de Kloosterman de módulo composto
    (`Int.norm_kloostermanSum_le_card_divisors`: |S(a, b; c)| ≤ τ(c)·√mdc(a, b, c)·√c) e os lemas
    de somas exponenciais (`expSumCap`, `norm_sum_Icc_ceil_floor_stdExp_le`,
    `Real.sum_filter_dvd_expSumCap_add_one_le`, `Real.sum_Icc_expSumCap_div_le`) vêm da PaperLib
    (google-deepmind/formal-papers, commit 73c76b4, Apache-2.0), módulo
    `NumberTheory/Farey/ModularHyperbola`, compilado aqui. A seção 1 e `soma_cap_mdc` copiam, para
    conjuntos finitos quaisquer, provas privadas desse módulo.
-/
import PaperLib.NumberTheory.Farey.ModularHyperbola
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

/-! ## 1. Expansão de Fourier da hipérbole modular para conjuntos finitos quaisquer

Cópia generalizada da prova de `Int.hyperbolaBoxCard_eq_sum_kloostermanSum` (PaperLib,
`NumberTheory/Farey/ModularHyperbola.lean`, Apache-2.0): lá os conjuntos são intervalos
`Icc ⌈α⌉ ⌊β⌋`; a prova vale para conjuntos finitos quaisquer. -/

lemma a1_isUnit {c : ℤ} {q : ℕ} (hc : Int.gcd c q = 1) : IsUnit (c : ZMod q) := by
  have hcop : Int.gcd c (q : ℤ) = 1 := by simpa [Int.gcd, Int.natAbs_natCast] using hc
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hcop with ⟨u, v, huv⟩
  refine IsUnit.of_mul_eq_one (u : ZMod q) ?_
  calc (c : ZMod q) * (u : ZMod q) = ((u * c + v * (q : ℤ) : ℤ) : ZMod q) := by
        push_cast; rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm]
    _ = 1 := by rw [huv, Int.cast_one]

lemma a1_ind_units {q : ℕ} [NeZero q] {c : ℤ}
    (hc : IsUnit (c : ZMod q)) (x y : ℤ) :
    (if x * y ≡ c [ZMOD q] then (1 : ℂ) else 0) =
      ∑ u : (ZMod q)ˣ,
        if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
          (1 : ℂ)
        else 0 := by
  rcases hc with ⟨uc, huc⟩
  by_cases hmod : x * y ≡ c [ZMOD q]
  · rw [ite_eq_left hmod]
    have hxy : (x : ZMod q) * (y : ZMod q) = (c : ZMod q) := by
      simpa only [Int.cast_mul] using (ZMod.intCast_eq_intCast_iff (x * y) c q).mpr hmod
    have hx_unit : IsUnit (x : ZMod q) := by
      refine IsUnit.of_mul_eq_one ((y : ZMod q) * ↑uc⁻¹) ?_
      rw [← mul_assoc, hxy, ← huc, Units.mul_inv]
    rcases hx_unit with ⟨u₀, hu₀⟩
    have hy₀ : (y : ZMod q) = (c : ZMod q) * ↑u₀⁻¹ := by
      calc
        (y : ZMod q) = ↑u₀⁻¹ * ((u₀ : ZMod q) * (y : ZMod q)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑u₀⁻¹ * ((x : ZMod q) * (y : ZMod q)) := by rw [hu₀]
        _ = (c : ZMod q) * ↑u₀⁻¹ := by rw [hxy, mul_comm]
    have hsum :
        (∑ u : (ZMod q)ˣ,
            if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
              (1 : ℂ)
            else 0) =
          if (x : ZMod q) = (u₀ : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u₀⁻¹ then
            (1 : ℂ)
          else 0 := by
      refine Finset.sum_eq_single u₀ (fun u _ hne ↦ ?_)
        (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
      exact ite_eq_right fun h ↦ hne (Units.ext (h.1.symm.trans hu₀.symm))
    rw [hsum, ite_eq_left ⟨hu₀.symm, hy₀⟩]
  · rw [ite_eq_right hmod]
    symm
    refine Finset.sum_eq_zero fun u _ ↦ ite_eq_right fun ⟨hx_eq, hy_eq⟩ ↦ hmod ?_
    rw [← ZMod.intCast_eq_intCast_iff (x * y) c q, Int.cast_mul, hx_eq, hy_eq,
      ← mul_assoc, mul_comm (u : ZMod q) (c : ZMod q), mul_assoc, Units.mul_inv, mul_one]

lemma a1_ind_eq_sum {q : ℕ} [NeZero q] (z w : ZMod q) :
    (if z = w then (q : ℂ) else 0) =
      ∑ a : ZMod q, ZMod.stdExpChar q (z * a) * ZMod.stdExpChar q ((-a) * w) := by
  have hs := ZMod.sum_stdExpChar_mul q (z - w)
  simp only [sub_eq_zero] at hs
  rw [← hs]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sub_mul, sub_eq_add_neg, ZMod.stdExpChar_add]
  congr 2; ring

lemma a1_ind2 {q : ℕ} [NeZero q] (u : (ZMod q)ˣ) (c x y : ℤ) :
    (if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
        (q : ℂ) ^ 2
      else 0) =
      ∑ a : ZMod q, ∑ b : ZMod q,
        (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((y : ZMod q) * b)) *
          ZMod.stdExpChar q ((-a) * (u : ZMod q) + (-b * (c : ZMod q)) * ↑u⁻¹) := by
  have hprod_if :
      (if (x : ZMod q) = (u : ZMod q) ∧ (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then
          (q : ℂ) ^ 2
        else 0) =
        (if (x : ZMod q) = (u : ZMod q) then (q : ℂ) else 0) *
          (if (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ then (q : ℂ) else 0) := by
    by_cases hx : (x : ZMod q) = (u : ZMod q) <;>
      by_cases hy : (y : ZMod q) = (c : ZMod q) * ↑u⁻¹ <;> simp [hx, hy, sq]
  rw [hprod_if, a1_ind_eq_sum, a1_ind_eq_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_assoc (-b) (c : ZMod q) ↑u⁻¹]
  calc
    (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((-a) * (u : ZMod q))) *
          (ZMod.stdExpChar q ((y : ZMod q) * b) * ZMod.stdExpChar q (-b * ((c : ZMod q) * ↑u⁻¹)))
      = (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((y : ZMod q) * b)) *
          (ZMod.stdExpChar q ((-a) * (u : ZMod q)) *
            ZMod.stdExpChar q (-b * ((c : ZMod q) * ↑u⁻¹))) := by ring
    _ = _ := by congr 1; rw [← ZMod.stdExpChar_add]

lemma a1_sum_zmod_range {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    (∑ a : ZMod q, f a) = ∑ a ∈ Finset.range q, f (a : ZMod q) := by
  symm
  refine Finset.sum_nbij (Nat.cast : ℕ → ZMod q) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    (fun _ _ ↦ rfl)
  · intro a₁ ha₁ a₂ ha₂ heq
    rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
    have hv := congrArg ZMod.val heq
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hv
  · intro a _
    exact ⟨a.val, Finset.mem_coe.mpr (Finset.mem_range.mpr (ZMod.val_lt a)),
      ZMod.natCast_zmod_val a⟩

lemma a1_sum_stdExpChar_eq {q : ℕ} (I : Finset ℤ) (a : ℕ) :
    (∑ x ∈ I, ZMod.stdExpChar q ((x : ZMod q) * (a : ZMod q))) =
      ∑ x ∈ I, CircleMethod.stdExp ((a : ℝ) * x / q) := by
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [show (x : ZMod q) * (a : ZMod q) = ((x * (a : ℤ) : ℤ) : ZMod q) by push_cast; ring,
    ZMod.stdExpChar_intCast]
  congr 1; push_cast; ring

/-- **Expansão de Fourier** da contagem na hipérbole `x·y ≡ c (mod q)` sobre `I₁ × I₂`
(conjuntos finitos quaisquer). -/
theorem a1_expansao {q : ℕ} (hq : 1 ≤ q) {c : ℤ} (hc : Int.gcd c q = 1) (I₁ I₂ : Finset ℤ) :
    ((((I₁ ×ˢ I₂).filter fun p : ℤ × ℤ => p.1 * p.2 ≡ c [ZMOD q]).card : ℕ) : ℂ) =
      (1 / (q : ℂ) ^ 2) *
        ∑ a ∈ Finset.range q, ∑ b ∈ Finset.range q,
          (∑ x ∈ I₁, CircleMethod.stdExp ((a : ℝ) * x / q)) *
            (∑ y ∈ I₂, CircleMethod.stdExp ((b : ℝ) * y / q)) *
            Int.kloostermanSum (-a) (-b * c) q := by
  have : NeZero q := ⟨by omega⟩
  have hq2_ne : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  have hcard : ((((I₁ ×ˢ I₂).filter fun p : ℤ × ℤ => p.1 * p.2 ≡ c [ZMOD q]).card : ℕ) : ℂ) =
      ∑ x ∈ I₁, ∑ y ∈ I₂, if x * y ≡ c [ZMOD q] then (1 : ℂ) else 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    simpa using Finset.sum_product (s := I₁) (t := I₂)
      (f := fun p : ℤ × ℤ ↦ if p.1 * p.2 ≡ c [ZMOD q] then (1 : ℂ) else 0)
  let g : ℤ → ℤ → ZMod q → ZMod q → (ZMod q)ˣ → ℂ := fun x y a b u ↦
    (ZMod.stdExpChar q ((x : ZMod q) * a) * ZMod.stdExpChar q ((y : ZMod q) * b)) *
      ZMod.stdExpChar q ((-a) * (u : ZMod q) + (-b * (c : ZMod q)) * ↑u⁻¹)
  have hscaled :
      (q : ℂ) ^ 2 * ((((I₁ ×ˢ I₂).filter fun p : ℤ × ℤ => p.1 * p.2 ≡ c [ZMOD q]).card : ℕ) : ℂ) =
        ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, g x y a b u := by
    rw [hcard, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [a1_ind_units (a1_isUnit hc) x y, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← a1_ind2 u c x y]
    split_ifs <;> ring
  have hswap :
      (∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, g x y a b u) =
        ∑ a : ZMod q, ∑ b : ZMod q, ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, g x y a b u := by
    calc
      ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, ∑ a : ZMod q, ∑ b : ZMod q, g x y a b u
        = ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ a : ZMod q, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, g x y a b u := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ x ∈ I₁, ∑ a : ZMod q, ∑ y ∈ I₂, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, g x y a b u :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a : ZMod q, ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ b : ZMod q, ∑ u : (ZMod q)ˣ, g x y a b u :=
          Finset.sum_comm
      _ = ∑ a : ZMod q, ∑ b : ZMod q, ∑ x ∈ I₁, ∑ y ∈ I₂, ∑ u : (ZMod q)ˣ, g x y a b u := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  have hexpand :
      (q : ℂ) ^ 2 * ((((I₁ ×ˢ I₂).filter fun p : ℤ × ℤ => p.1 * p.2 ≡ c [ZMOD q]).card : ℕ) : ℂ) =
        ∑ a : ZMod q, ∑ b : ZMod q,
          (∑ x ∈ I₁, ZMod.stdExpChar q ((x : ZMod q) * a)) *
            (∑ y ∈ I₂, ZMod.stdExpChar q ((y : ZMod q) * b)) *
            ∑ u : (ZMod q)ˣ,
              ZMod.stdExpChar q ((-a) * (u : ZMod q) + (-b * (c : ZMod q)) * ↑u⁻¹) := by
    rw [hscaled, hswap]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiv := congrArg ((1 / (q : ℂ) ^ 2) * ·) hexpand
  rw [← mul_assoc, one_div_mul_cancel hq2_ne, one_mul] at hdiv
  rw [hdiv]; congr 1
  rw [a1_sum_zmod_range]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [a1_sum_zmod_range]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hk_eq :
      (∑ u : (ZMod q)ˣ,
          ZMod.stdExpChar q ((-(a : ZMod q)) * (u : ZMod q) +
            (-(b : ZMod q) * (c : ZMod q)) * ↑u⁻¹)) =
        Int.kloostermanSum (-a) (-b * c) q := by
    rw [Int.kloostermanSum_eq_sum]
    exact Finset.sum_congr rfl fun u _ ↦ congrArg (ZMod.stdExpChar q) (by push_cast; ring)
  rw [a1_sum_stdExpChar_eq I₁ a, a1_sum_stdExpChar_eq I₂ b, hk_eq]

/-! ## 2. A progressão aritmética no lado `y` -/

theorem filtro_PA {s : ℕ} (hs : 1 ≤ s) (y₀ : ℤ) (α β : ℝ) :
    (Icc ⌈α⌉ ⌊β⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]) =
      (Icc ⌈(α - y₀) / s⌉ ⌊(β - y₀) / s⌋).image (fun t : ℤ => y₀ + s * t) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  ext y
  simp only [mem_filter, mem_Icc, mem_image]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    obtain ⟨t, ht⟩ : (s : ℤ) ∣ y - y₀ := (Int.ModEq.dvd h3.symm)
    have hyR : (y : ℝ) = y₀ + s * t := by
      have : ((y - y₀ : ℤ) : ℝ) = ((s * t : ℤ) : ℝ) := by rw [ht]
      push_cast at this; linarith
    have ha : α ≤ (y : ℝ) := Int.ceil_le.mp h1
    have hb : (y : ℝ) ≤ β := Int.le_floor.mp h2
    refine ⟨t, ⟨?_, ?_⟩, by linarith⟩
    · rw [Int.ceil_le, div_le_iff₀ hs0]; nlinarith
    · rw [Int.le_floor, le_div_iff₀ hs0]; nlinarith
  · rintro ⟨t, ⟨h1, h2⟩, rfl⟩
    have ha : (α - y₀) / s ≤ (t : ℝ) := Int.ceil_le.mp h1
    have hb : (t : ℝ) ≤ (β - y₀) / s := Int.le_floor.mp h2
    rw [div_le_iff₀ hs0] at ha
    rw [le_div_iff₀ hs0] at hb
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Int.ceil_le]; push_cast; nlinarith
    · rw [Int.le_floor]; push_cast; nlinarith
    · show (y₀ + s * t) % s = y₀ % s
      simp [Int.add_mul_emod_self_left]

theorem card_filtro_PA {s : ℕ} (hs : 1 ≤ s) (y₀ : ℤ) (α β : ℝ) :
    ((Icc ⌈α⌉ ⌊β⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s])).card =
      (Icc ⌈(α - y₀) / s⌉ ⌊(β - y₀) / s⌋).card := by
  rw [filtro_PA hs]
  refine card_image_of_injective _ ?_
  intro t₁ t₂ h
  have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have : (s : ℤ) * t₁ = s * t₂ := by simpa using h
  exact mul_left_cancel₀ hs' this

theorem coef_PA (q : ℕ) {s : ℕ} (hs : 1 ≤ s) (y₀ : ℤ) (α β : ℝ) (b : ℕ) :
    ∑ y ∈ (Icc ⌈α⌉ ⌊β⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]), stdExp ((b : ℝ) * y / q) =
      stdExp ((b : ℝ) * y₀ / q) *
        ∑ t ∈ Icc ⌈(α - y₀) / s⌉ ⌊(β - y₀) / s⌋, stdExp (t * ((b : ℝ) * s / q)) := by
  rw [filtro_PA hs, sum_image]
  · rw [mul_sum]; refine sum_congr rfl fun t _ => ?_
    rw [← stdExp_add]; congr 1; push_cast; ring
  · intro t₁ _ t₂ _ h
    have hs' : (s : ℤ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
    have : (s : ℤ) * t₁ = s * t₂ := by simpa using h
    exact mul_left_cancel₀ hs' this

/-- Cota da soma geométrica sobre a progressão. -/
theorem norma_coef_PA (q : ℕ) {s : ℕ} (hs : 1 ≤ s) (y₀ : ℤ) {α β : ℝ} (hαβ : α ≤ β) (b : ℕ) :
    ‖∑ y ∈ (Icc ⌈α⌉ ⌊β⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]), stdExp ((b : ℝ) * y / q)‖ ≤
      Real.expSumCap ((β - α) / s) ((b : ℝ) * s / q) + 1 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  rw [coef_PA q hs, norm_mul, norm_stdExp, one_mul]
  refine norm_sum_Icc_ceil_floor_stdExp_le (div_nonneg (by linarith) hs0.le) ?_ _
  rw [div_sub_div_same]; apply le_of_eq; ring

/-! ## 3. Cotas de `expSumCap` -/

theorem cap_le_cap {Y : ℝ} {m b : ℕ} (hm : 1 ≤ m) (hb : ¬ m ∣ b) :
    Real.expSumCap Y ((b : ℝ) / m) ≤ Real.expSumCap (m : ℝ) ((b : ℝ) / m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hd : (1 : ℝ) / m ≤ Real.distInt ((b : ℝ) / m) := by
    obtain ⟨k, hk⟩ := Real.exists_int_distInt_eq ((b : ℝ) / m)
    rw [hk]
    have hne : (b : ℤ) - k * m ≠ 0 := by
      intro h; apply hb
      have : (m : ℤ) ∣ (b : ℤ) := ⟨k, by linarith⟩
      exact_mod_cast this
    have h1 : (1 : ℝ) ≤ |(b : ℝ) - k * m| := by
      have : (1 : ℤ) ≤ |(b : ℤ) - k * m| := Int.one_le_abs hne
      exact_mod_cast this
    rw [show (b : ℝ) / m - k = ((b : ℝ) - k * m) / m by field_simp, abs_div,
      abs_of_pos hm0]
    exact div_le_div_of_nonneg_right h1 hm0.le
  have hpos : 0 < Real.distInt ((b : ℝ) / m) := lt_of_lt_of_le (by positivity) hd
  rw [Real.expSumCap_of_distInt_pos hpos, Real.expSumCap_of_distInt_pos hpos]
  have hinv : (Real.distInt ((b : ℝ) / m))⁻¹ ≤ m := by
    rw [inv_le_comm₀ hpos hm0]; simpa [one_div] using hd
  rw [min_eq_right hinv]; exact min_le_right _ _

theorem cap_mod (Y : ℝ) {m : ℕ} (b : ℕ) :
    Real.expSumCap Y ((b : ℝ) / m) = Real.expSumCap Y (((b % m : ℕ) : ℝ) / m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have h := Nat.mod_add_div b m
  have h' : (b : ℝ) = ((b % m : ℕ) : ℝ) + m * ((b / m : ℕ) : ℝ) := by exact_mod_cast h.symm
  have : (b : ℝ) / m = ((b % m : ℕ) : ℝ) / m + (((b / m : ℕ) : ℤ) : ℝ) := by
    rw [Int.cast_natCast, h', add_div, mul_div_cancel_left₀ _ hm0]
  rw [this, Real.expSumCap_add_intCast_right]

/-- Soma de `f (b % m)` sobre `b < s·m`. -/
theorem soma_mod (f : ℕ → ℝ) (s m : ℕ) :
    ∑ b ∈ range (s * m), f (b % m) = s * ∑ r ∈ range m, f r := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * m = k * m + m by ring, sum_range_add, ih]
    have : ∑ x ∈ range m, f ((k * m + x) % m) = ∑ r ∈ range m, f r := by
      refine sum_congr rfl fun x hx => ?_
      rw [mem_range] at hx
      rw [show k * m + x = x + m * k by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
    rw [this]; push_cast; ring

/-- Soma das cotas com o peso `√mdc` (cópia do argumento de fibras de PaperLib). -/
theorem soma_cap_mdc {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) * (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1) ≤
      (q : ℝ) * (q.divisors.card : ℝ) * (2 * Real.log q + 3) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlog_nn : 0 ≤ 2 * Real.log q + 3 := by linarith [Real.log_nonneg h1q]
  let w : ℕ → ℝ := fun a ↦ Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1
  have hw_nn : ∀ a, 0 ≤ w a := fun a ↦ add_nonneg (Real.expSumCap_nonneg hq_pos.le _) zero_le_one
  have hfiber :
      (∑ a ∈ Finset.Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) * w a) =
        ∑ g ∈ q.divisors,
          ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
            Real.sqrt (Nat.gcd a q) * w a := by
    symm
    refine Finset.sum_fiberwise_of_maps_to (fun a _ ↦ ?_) _
    exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right a q, by omega⟩
  show (∑ a ∈ Finset.Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) * w a) ≤ _
  rw [hfiber]
  calc
    ∑ g ∈ q.divisors,
        ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
          Real.sqrt (Nat.gcd a q) * w a
      ≤ ∑ g ∈ q.divisors, Real.sqrt g * ((q : ℝ) / g * (2 * Real.log q + 3)) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hcongr :
            (∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g),
                Real.sqrt (Nat.gcd a q) * w a) =
              Real.sqrt g *
                ∑ a ∈ (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g), w a := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
        rw [hcongr]
        refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
        have hsub :
            (Finset.Icc 1 (q - 1)).filter (fun a ↦ Nat.gcd a q = g) ⊆
              (Finset.Icc 1 (q - 1)).filter (g ∣ ·) := by
          intro a ha; rw [Finset.mem_filter] at ha ⊢; exact ⟨ha.1, ha.2 ▸ Nat.gcd_dvd_left a q⟩
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ ↦ hw_nn a).trans
          (Real.sum_filter_dvd_expSumCap_add_one_le hq (Nat.dvd_of_mem_divisors hg))
    _ ≤ ∑ _g ∈ q.divisors, (q : ℝ) * (2 * Real.log q + 3) := by
        refine Finset.sum_le_sum fun g hg ↦ ?_
        have hg1 : 1 ≤ g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) hq
        have hg_posR : (0 : ℝ) < g := Nat.cast_pos.mpr hg1
        have hsqrt_le : Real.sqrt g ≤ g := by
          nlinarith [Real.sq_sqrt hg_posR.le, show (1 : ℝ) ≤ g by exact_mod_cast hg1]
        rw [show Real.sqrt g * ((q : ℝ) / g * (2 * Real.log q + 3)) =
            (Real.sqrt g / g) * ((q : ℝ) * (2 * Real.log q + 3)) by ring]
        exact mul_le_of_le_one_left (by positivity) ((div_le_one hg_posR).mpr hsqrt_le)
    _ = (q : ℝ) * (q.divisors.card : ℝ) * (2 * Real.log q + 3) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Soma das cotas sem peso. -/
theorem soma_cap {q : ℕ} (hq : 1 ≤ q) :
    ∑ a ∈ Icc 1 (q - 1), (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1) ≤
      (q : ℝ) * (2 * Real.log q + 3) := by
  rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have h1 := Real.sum_Icc_expSumCap_div_le (Y := (q : ℝ)) hq
  have h2 : ((q - 1 + 1 - 1 : ℕ) : ℝ) ≤ q := by exact_mod_cast (by omega : q - 1 + 1 - 1 ≤ q)
  nlinarith


/-! ## 4. A contagem torcida -/

/-- `#{(x, y) ∈ [⌈α₁⌉, ⌊β₁⌋] × [⌈α₂⌉, ⌊β₂⌋] : y ≡ y₀ (mod s), x·y ≡ w (mod q)}`. -/
noncomputable def hipTorc (q s : ℕ) (w y₀ : ℤ) (α₁ β₁ α₂ β₂ : ℝ) : ℕ :=
  ((Icc ⌈α₁⌉ ⌊β₁⌋ ×ˢ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s])).filter
    fun p : ℤ × ℤ => p.1 * p.2 ≡ w [ZMOD q]).card

/-- `#{y < q : mdc(y, q) = 1, y ≡ y₀ (mod s)}`. -/
noncomputable def nUnid (q s : ℕ) (y₀ : ℤ) : ℕ :=
  ((range q).filter fun y : ℕ => Nat.Coprime y q ∧ (y : ℤ) ≡ y₀ [ZMOD s]).card

/-- O erro da contagem torcida. -/
noncomputable def Etorc (q s : ℕ) (L : ℝ) : ℝ :=
  8 * s * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (2 * Real.log q + 3) ^ 2 * (1 + L / q)

/-- Ortogonalidade em `range s`. -/
theorem ortog_range {s : ℕ} (hs : 1 ≤ s) (n : ℤ) :
    ∑ j ∈ range s, stdExp ((j : ℝ) * n / s) = if (s : ℤ) ∣ n then (s : ℂ) else 0 := by
  have : NeZero s := ⟨by omega⟩
  rw [← ZMod.sum_stdExpChar_intCast_mul s n, a1_sum_zmod_range]
  refine sum_congr rfl fun j _ => ?_
  rw [show (n : ZMod s) * (j : ZMod s) = ((n * j : ℤ) : ZMod s) by push_cast; ring,
    ZMod.stdExpChar_intCast]
  congr 1; push_cast; ring

/-- As unidades `u` com `w·u⁻¹ ≡ y₀ (mod s)` são `nUnid q s y₀`. -/
theorem conta_unidades {q s : ℕ} [NeZero q] (hsq : s ∣ q) {w : ℤ} (hw : Int.gcd w q = 1)
    (y₀ : ℤ) :
    ((univ : Finset (ZMod q)ˣ).filter fun u =>
        (s : ℤ) ∣ y₀ - w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)).card = nUnid q s y₀ := by
  set W := (a1_isUnit hw).unit with hW
  have hWc : (W : ZMod q) = (w : ZMod q) := IsUnit.unit_spec _
  have hkey : ∀ u : (ZMod q)ˣ, w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) ≡
      ((((W * u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) [ZMOD s] := by
    intro u
    have h1 : ((w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ZMod q) =
        (((((W * u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℕ) : ℤ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, hWc]
    exact ((ZMod.intCast_eq_intCast_iff _ _ _).mp h1).of_dvd (Int.natCast_dvd_natCast.mpr hsq)
  unfold nUnid
  refine card_bij (fun u _ => ((W * u⁻¹ : (ZMod q)ˣ) : ZMod q).val) ?_ ?_ ?_
  · intro u hu
    simp only [mem_filter, mem_univ, true_and] at hu
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime _, ?_⟩
    exact (hkey u).symm.trans (Int.modEq_iff_dvd.mpr hu)
  · intro u₁ _ u₂ _ h
    have h' := ZMod.val_injective q h
    have h'' : (W * u₁⁻¹ : (ZMod q)ˣ) = W * u₂⁻¹ := Units.ext h'
    exact inv_injective (mul_left_cancel h'')
  · intro y hy
    simp only [mem_filter, mem_range] at hy
    obtain ⟨hyq, hcop, hmod⟩ := hy
    set V := ZMod.unitOfCoprime y hcop with hV
    have hu : W * ((V⁻¹ * W)⁻¹) = V := by group
    refine ⟨V⁻¹ * W, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      have h3 := hkey (V⁻¹ * W)
      rw [hu] at h3
      have hval : ((V : ZMod q).val : ℤ) = y := by
        rw [hV, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hyq]
      rw [hval] at h3
      exact Int.modEq_iff_dvd.mp (h3.trans hmod)
    · show ((W * (V⁻¹ * W)⁻¹ : (ZMod q)ˣ) : ZMod q).val = y
      rw [hu, hV, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt hyq]

/-- Os índices `b < s·q'` divisíveis por `q'` são `j·q'`, `j < s`. -/
theorem B0_imagem {s q' : ℕ} (hq' : 1 ≤ q') :
    (range (s * q')).filter (fun b => q' ∣ b) = (range s).image (fun j => j * q') := by
  ext b
  simp only [mem_filter, mem_range, mem_image]
  constructor
  · rintro ⟨hb, k, rfl⟩
    refine ⟨k, ?_, by ring⟩
    by_contra h
    have : s * q' ≤ q' * k := by nlinarith
    omega
  · rintro ⟨j, hj, rfl⟩
    exact ⟨by nlinarith, dvd_mul_left q' j⟩

theorem soma_B1_mod (h : ℕ → ℝ) (h0 : h 0 = 0) {s q' : ℕ} (hq' : 1 ≤ q') :
    ∑ b ∈ (range (s * q')).filter (fun b => ¬ q' ∣ b), h (b % q') =
      s * ∑ r ∈ Icc 1 (q' - 1), h r := by
  have hsplit := sum_filter_add_sum_filter_not (range (s * q')) (fun b => q' ∣ b)
    (fun b => h (b % q'))
  have hzero : ∑ b ∈ (range (s * q')).filter (fun b => q' ∣ b), h (b % q') = 0 := by
    refine sum_eq_zero fun b hb => ?_
    rw [mem_filter] at hb
    rw [Nat.mod_eq_zero_of_dvd hb.2, h0]
  rw [hzero, zero_add, soma_mod] at hsplit
  rw [hsplit]
  congr 1
  have hr : range q' = insert 0 (Icc 1 (q' - 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hr, sum_insert (by simp), h0, zero_add]

theorem card_divisors_mono {q q' : ℕ} (hq : 1 ≤ q) (h : q' ∣ q) :
    (q'.divisors.card : ℝ) ≤ q.divisors.card := by
  exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd (by omega) h)

/-- Cota de `‖F b‖` fora dos múltiplos de `q'`. -/
theorem norma_F_B1 {q s q' : ℕ} (hs : 1 ≤ s) (hq' : 1 ≤ q') (hqd : q = s * q') (y₀ : ℤ)
    {α₂ β₂ : ℝ} (h2 : α₂ ≤ β₂) {b : ℕ} (hb : ¬ q' ∣ b) :
    ‖∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]), stdExp ((b : ℝ) * y / q)‖ ≤
      Real.expSumCap (q' : ℝ) (((b % q' : ℕ) : ℝ) / q') + 1 := by
  have h := norma_coef_PA q hs y₀ h2 b
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hq0 : (q' : ℝ) ≠ 0 := by positivity
  have he : (b : ℝ) * s / q = (b : ℝ) / q' := by
    rw [hqd]; push_cast; field_simp
  rw [he] at h
  refine h.trans ?_
  have h1 := cap_le_cap (Y := (β₂ - α₂) / s) hq' hb
  have h3 := cap_mod (q' : ℝ) (m := q') b
  linarith

/-- Soma das normas de `F b` sobre `b < q`. -/
theorem soma_normas_F {q s q' : ℕ} (hs : 1 ≤ s) (hq' : 1 ≤ q') (hqd : q = s * q') (y₀ : ℤ)
    {α₂ β₂ : ℝ} (h2 : α₂ ≤ β₂) :
    ∑ b ∈ range q,
        ‖∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]), stdExp ((b : ℝ) * y / q)‖
      ≤ (β₂ - α₂) + s + q * (2 * Real.log q + 3) := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hq1 : 1 ≤ q := by rw [hqd]; nlinarith
  set Yf := (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]) with hYf
  have hcardT : (Yf.card : ℝ) ≤ (β₂ - α₂) / s + 1 := by
    rw [hYf, card_filtro_PA hs]
    have hab : (α₂ - y₀) / s ≤ (β₂ - y₀) / s := by
      apply div_le_div_of_nonneg_right _ hs0.le; linarith
    have := Int.abs_card_Icc_ceil_floor_sub_le hab
    rw [abs_le] at this
    have he : (β₂ - y₀) / s - (α₂ - y₀) / s = (β₂ - α₂) / s := by ring
    linarith [this.2]
  have hnormF : ∀ b : ℕ, ‖∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)‖ ≤ Yf.card := by
    intro b
    refine (norm_sum_le _ _).trans ?_
    simp [norm_stdExp]
  rw [← sum_filter_add_sum_filter_not (range q) (fun b => q' ∣ b)]
  have hB0 : ∑ b ∈ (range q).filter (fun b => q' ∣ b),
      ‖∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)‖ ≤ (β₂ - α₂) + s := by
    calc _ ≤ ∑ b ∈ (range q).filter (fun b => q' ∣ b), (Yf.card : ℝ) :=
          sum_le_sum fun b _ => hnormF b
      _ = ((range q).filter (fun b => q' ∣ b)).card * (Yf.card : ℝ) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ s * ((β₂ - α₂) / s + 1) := by
          have hc : (((range q).filter (fun b => q' ∣ b)).card : ℝ) ≤ s := by
            rw [hqd, B0_imagem hq']
            exact_mod_cast card_image_le.trans (by simp)
          exact mul_le_mul hc hcardT (by positivity) hs0.le
      _ = (β₂ - α₂) + s := by field_simp
  have hB1 : ∑ b ∈ (range q).filter (fun b => ¬ q' ∣ b),
      ‖∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)‖ ≤ q * (2 * Real.log q + 3) := by
    let h : ℕ → ℝ := fun r => if r = 0 then 0 else Real.expSumCap (q' : ℝ) ((r : ℝ) / q') + 1
    have hle : ∀ b ∈ (range q).filter (fun b => ¬ q' ∣ b),
        ‖∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)‖ ≤ h (b % q') := by
      intro b hb
      rw [mem_filter] at hb
      have hne : b % q' ≠ 0 := fun h0 => hb.2 (Nat.dvd_of_mod_eq_zero h0)
      simp only [h, hne, ↓reduceIte]
      exact norma_F_B1 hs hq' hqd y₀ h2 hb.2
    refine (sum_le_sum hle).trans ?_
    rw [hqd, soma_B1_mod h (by simp [h]) hq']
    have hsum : ∑ r ∈ Icc 1 (q' - 1), h r =
        ∑ r ∈ Icc 1 (q' - 1), (Real.expSumCap (q' : ℝ) ((r : ℝ) / q') + 1) := by
      refine sum_congr rfl fun r hr => ?_
      rw [mem_Icc] at hr
      simp only [h, show r ≠ 0 by omega, ↓reduceIte]
    rw [hsum]
    have hc := soma_cap hq'
    have hlog : Real.log q' ≤ Real.log ((s * q' : ℕ) : ℝ) := by
      apply Real.log_le_log (by positivity)
      have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
      have hq'1 : (0 : ℝ) ≤ q' := by positivity
      push_cast; nlinarith
    push_cast
    have hlog' : Real.log q' ≤ Real.log ((s : ℝ) * q') := by simpa using hlog
    have hq'0 : (0 : ℝ) ≤ q' := by positivity
    calc (s : ℝ) * ∑ r ∈ Icc 1 (q' - 1), (Real.expSumCap (q' : ℝ) ((r : ℝ) / q') + 1)
        ≤ s * ((q' : ℝ) * (2 * Real.log q' + 3)) := mul_le_mul_of_nonneg_left hc hs0.le
      _ ≤ s * ((q' : ℝ) * (2 * Real.log ((s : ℝ) * q') + 3)) := by
          gcongr
      _ = (s : ℝ) * q' * (2 * Real.log ((s : ℝ) * q') + 3) := by ring
  linarith

/-- O resto `R2`: frequências `a ≠ 0`. -/
theorem cota_R2 {q s q' : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hq' : 1 ≤ q') (hqd : q = s * q')
    (w y₀ : ℤ) {α₁ β₁ α₂ β₂ : ℝ} (h2 : α₂ ≤ β₂) (hl1 : β₁ - α₁ ≤ q) :
    ‖∑ a ∈ Icc 1 (q - 1), ∑ b ∈ range q,
        (∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp ((a : ℝ) * x / q)) *
        (∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]), stdExp ((b : ℝ) * y / q)) *
        Int.kloostermanSum (-(a : ℤ)) (-(b : ℤ) * w) q‖ ≤
      (q : ℝ) * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (2 * Real.log q + 3) *
        ((β₂ - α₂) + s + q * (2 * Real.log q + 3)) := by
  set Yf := (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]) with hYf
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set τ : ℝ := (q.divisors.card : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  set F : ℕ → ℝ := fun b => ‖∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)‖ with hF
  have hterm : ∀ a ∈ Icc 1 (q - 1), ∀ b ∈ range q,
      ‖(∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp ((a : ℝ) * x / q)) *
        (∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)) *
        Int.kloostermanSum (-(a : ℤ)) (-(b : ℤ) * w) q‖ ≤
      (τ * Real.sqrt q) * ((Real.sqrt (Nat.gcd a q) *
        (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1)) * F b) := by
    intro a _ b _
    rw [norm_mul, norm_mul]
    have hE := CircleMethod.norm_sum_Icc_ceil_floor_stdExp_div_le hq hl1 (a : ℤ)
    push_cast at hE
    have hK := Int.norm_kloostermanSum_le_card_divisors hq (-(a : ℤ)) (-(b : ℤ) * w)
    have hg : Nat.gcd (Int.gcd (-(a : ℤ)) (-(b : ℤ) * w)) q ≤ Nat.gcd a q := by
      apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega))
      apply Nat.gcd_dvd_gcd_of_dvd_left
      have : Int.gcd (-(a : ℤ)) (-(b : ℤ) * w) ∣ (-(a : ℤ)).natAbs := Int.gcd_dvd_natAbs_left _ _
      simpa using this
    have hsq : Real.sqrt (Nat.gcd (Int.gcd (-(a : ℤ)) (-(b : ℤ) * w)) q) ≤
        Real.sqrt (Nat.gcd a q) := Real.sqrt_le_sqrt (by exact_mod_cast hg)
    have hK' : ‖Int.kloostermanSum (-(a : ℤ)) (-(b : ℤ) * w) q‖ ≤
        τ * Real.sqrt (Nat.gcd a q) * Real.sqrt q := by
      refine hK.trans ?_
      gcongr
    have hcap0 : 0 ≤ Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1 :=
      add_nonneg (Real.expSumCap_nonneg hq0.le _) zero_le_one
    calc ‖∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp ((a : ℝ) * x / q)‖ * F b *
          ‖Int.kloostermanSum (-(a : ℤ)) (-(b : ℤ) * w) q‖
        ≤ (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1) * F b *
            (τ * Real.sqrt (Nat.gcd a q) * Real.sqrt q) := by
          gcongr
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_sum fun a ha => (norm_sum_le _ _).trans
    (sum_le_sum fun b hb => hterm a ha b hb)).trans ?_
  have hfact : ∑ a ∈ Icc 1 (q - 1), ∑ b ∈ range q, (τ * Real.sqrt q) *
      ((Real.sqrt (Nat.gcd a q) * (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1)) * F b) =
      (τ * Real.sqrt q) * (∑ a ∈ Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) *
        (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1)) * (∑ b ∈ range q, F b) := by
    rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
  rw [hfact]
  have hA := soma_cap_mdc hq
  have hB := soma_normas_F hs hq' hqd y₀ h2
  have hA0 : 0 ≤ ∑ a ∈ Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) *
        (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1) :=
    sum_nonneg fun a _ => mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (Real.expSumCap_nonneg hq0.le _) zero_le_one)
  have hB0 : 0 ≤ ∑ b ∈ range q, F b := sum_nonneg fun b _ => norm_nonneg _
  calc τ * Real.sqrt q * (∑ a ∈ Icc 1 (q - 1), Real.sqrt (Nat.gcd a q) *
        (Real.expSumCap (q : ℝ) ((a : ℝ) / q) + 1)) * (∑ b ∈ range q, F b)
      ≤ τ * Real.sqrt q * ((q : ℝ) * τ * (2 * Real.log q + 3)) *
          ((β₂ - α₂) + s + q * (2 * Real.log q + 3)) := by
        gcongr
  _ = _ := by rw [hτ]; ring

/-- O resto `R1`: `a = 0`, `b` fora dos múltiplos de `q'`. -/
theorem cota_R1 {q s q' : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hq' : 1 ≤ q') (hqd : q = s * q')
    {w : ℤ} (hw : Int.gcd w q = 1) (y₀ : ℤ) {α₁ β₁ α₂ β₂ : ℝ} (h2 : α₂ ≤ β₂)
    (hl1 : β₁ - α₁ ≤ q) :
    ‖∑ b ∈ (range q).filter (fun b => ¬ q' ∣ b),
        (∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp (((0 : ℕ) : ℝ) * x / q)) *
        (∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]), stdExp ((b : ℝ) * y / q)) *
        Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-(b : ℤ) * w) q‖ ≤
      2 * (q : ℝ) ^ 2 * Real.sqrt s * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q *
        (2 * Real.log q + 3) := by
  set Yf := (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]) with hYf
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set τ : ℝ := (q.divisors.card : ℝ) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hcop : Nat.Coprime w.natAbs q := by simpa [Int.gcd] using hw
  have hE0 : ‖∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp (((0 : ℕ) : ℝ) * x / q)‖ ≤ 2 * q := by
    simp only [Nat.cast_zero, zero_mul, zero_div, stdExp_zero, sum_const, nsmul_eq_mul,
      mul_one, Complex.norm_natCast]
    have := Int.card_Icc_ceil_floor_le_add_one hl1
    have h' : ((Icc ⌈α₁⌉ ⌊β₁⌋).card : ℝ) ≤ q + 1 := by exact_mod_cast this
    have h1q : (1 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  let h : ℕ → ℝ := fun r => if r = 0 then 0 else
    Real.sqrt (Nat.gcd r q') * (Real.expSumCap (q' : ℝ) ((r : ℝ) / q') + 1)
  have hterm : ∀ b ∈ (range q).filter (fun b => ¬ q' ∣ b),
      ‖(∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp (((0 : ℕ) : ℝ) * x / q)) *
        (∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)) *
        Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-(b : ℤ) * w) q‖ ≤
      (2 * q * τ * Real.sqrt s * Real.sqrt q) * h (b % q') := by
    intro b hb
    rw [mem_filter] at hb
    have hne : b % q' ≠ 0 := fun h0 => hb.2 (Nat.dvd_of_mod_eq_zero h0)
    simp only [h, hne, ↓reduceIte]
    rw [norm_mul, norm_mul]
    have hF := norma_F_B1 hs hq' hqd y₀ h2 hb.2
    have hK := Int.norm_kloostermanSum_le_card_divisors hq (-((0 : ℕ) : ℤ)) (-(b : ℤ) * w)
    have hg1 : Nat.gcd (Int.gcd (-((0 : ℕ) : ℤ)) (-(b : ℤ) * w)) q = Nat.gcd b q := by
      simpa [Int.gcd, Int.natAbs_mul] using hcop.gcd_mul_right_cancel b
    have hg2 : (Nat.gcd b q : ℝ) ≤ s * Nat.gcd (b % q') q' := by
      have hd : Nat.gcd b (s * q') ∣ s * Nat.gcd b q' := by
        rw [← Nat.gcd_mul_left s b q']
        exact Nat.dvd_gcd (Dvd.dvd.mul_left (Nat.gcd_dvd_left _ _) s) (Nat.gcd_dvd_right _ _)
      have hle : Nat.gcd b (s * q') ≤ s * Nat.gcd b q' :=
        Nat.le_of_dvd (Nat.mul_pos (by omega) (Nat.gcd_pos_of_pos_right _ (by omega))) hd
      have hbq : Nat.gcd b q' = Nat.gcd (b % q') q' := by
        rw [Nat.gcd_comm, Nat.gcd_rec]
      rw [hqd]
      have : Nat.gcd b (s * q') ≤ s * Nat.gcd (b % q') q' := by
        rw [← hbq]; exact hle
      exact_mod_cast this
    have hsqrt : Real.sqrt (Nat.gcd b q) ≤ Real.sqrt s * Real.sqrt (Nat.gcd (b % q') q') := by
      rw [← Real.sqrt_mul hs0.le]; exact Real.sqrt_le_sqrt hg2
    have hK' : ‖Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-(b : ℤ) * w) q‖ ≤
        τ * (Real.sqrt s * Real.sqrt (Nat.gcd (b % q') q')) * Real.sqrt q := by
      refine hK.trans ?_
      rw [hg1]
      gcongr
    have hcap0 : 0 ≤ Real.expSumCap (q' : ℝ) (((b % q' : ℕ) : ℝ) / q') + 1 :=
      add_nonneg (Real.expSumCap_nonneg (by positivity) _) zero_le_one
    calc ‖∑ x ∈ Icc ⌈α₁⌉ ⌊β₁⌋, stdExp (((0 : ℕ) : ℝ) * x / q)‖ *
          ‖∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)‖ *
          ‖Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-(b : ℤ) * w) q‖
        ≤ (2 * q) * (Real.expSumCap (q' : ℝ) (((b % q' : ℕ) : ℝ) / q') + 1) *
            (τ * (Real.sqrt s * Real.sqrt (Nat.gcd (b % q') q')) * Real.sqrt q) := by
          gcongr
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum, hqd, soma_B1_mod h (by simp [h]) hq']
  have hsum : ∑ r ∈ Icc 1 (q' - 1), h r =
      ∑ r ∈ Icc 1 (q' - 1), Real.sqrt (Nat.gcd r q') *
        (Real.expSumCap (q' : ℝ) ((r : ℝ) / q') + 1) := by
    refine sum_congr rfl fun r hr => ?_
    rw [mem_Icc] at hr
    simp only [h, show r ≠ 0 by omega, ↓reduceIte]
  rw [hsum]
  have hc := soma_cap_mdc hq'
  have hτ' : (q'.divisors.card : ℝ) ≤ τ := card_divisors_mono hq (by rw [hqd]; exact dvd_mul_left _ _)
  have hlog : Real.log q' ≤ Real.log q := by
    apply Real.log_le_log (by positivity)
    have : q' ≤ q := by rw [hqd]; nlinarith
    exact_mod_cast this
  have hlog0 : 0 ≤ 2 * Real.log q' + 3 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ q' by exact_mod_cast hq'); linarith
  have hqq : (q : ℝ) = s * q' := by rw [hqd]; push_cast; ring
  rw [← hqd]
  calc 2 * q * τ * Real.sqrt s * Real.sqrt q * (s * ∑ r ∈ Icc 1 (q' - 1),
        Real.sqrt (Nat.gcd r q') * (Real.expSumCap (q' : ℝ) ((r : ℝ) / q') + 1))
      ≤ 2 * q * τ * Real.sqrt s * Real.sqrt q * (s * ((q' : ℝ) * τ * (2 * Real.log q + 3))) := by
        gcongr
        calc _ ≤ (q' : ℝ) * (q'.divisors.card : ℝ) * (2 * Real.log q' + 3) := hc
          _ ≤ (q' : ℝ) * τ * (2 * Real.log q + 3) := by gcongr
    _ = 2 * (q : ℝ) ^ 2 * Real.sqrt s * τ ^ 2 * Real.sqrt q * (2 * Real.log q + 3) := by
        rw [hqq]; ring


/-- O termo principal exato: frequências `a = 0`, `b = j·q'`. -/
theorem soma_B0 {q s q' : ℕ} [NeZero q] (hs : 1 ≤ s) (hq' : 1 ≤ q') (hqd : q = s * q') {w : ℤ}
    (hw : Int.gcd w q = 1) (y₀ : ℤ) (X : Finset ℤ) (α₂ β₂ : ℝ) :
    ∑ j ∈ range s, (∑ x ∈ X, stdExp (((0 : ℕ) : ℝ) * x / q)) *
        (∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]),
          stdExp (((j * q' : ℕ) : ℝ) * y / q)) *
        Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-((j * q' : ℕ) : ℤ) * w) q =
      (X.card : ℂ) * ((Icc ⌈(α₂ - y₀) / s⌉ ⌊(β₂ - y₀) / s⌋).card : ℂ) * s *
        (nUnid q s y₀ : ℂ) := by
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hq'0 : (q' : ℝ) ≠ 0 := by positivity
  have hqR : (q : ℝ) = s * q' := by rw [hqd]; push_cast; ring
  set T := Icc ⌈(α₂ - y₀) / s⌉ ⌊(β₂ - y₀) / s⌋ with hT
  have hE0 : (∑ x ∈ X, stdExp (((0 : ℕ) : ℝ) * x / q)) = (X.card : ℂ) := by simp
  have hF : ∀ j : ℕ, (∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]),
      stdExp (((j * q' : ℕ) : ℝ) * y / q)) = (T.card : ℂ) * stdExp ((j : ℝ) * y₀ / s) := by
    intro j
    rw [coef_PA q hs]
    have h1 : ∀ t ∈ T, stdExp ((t : ℝ) * (((j * q' : ℕ) : ℝ) * s / q)) = 1 := by
      intro t _
      have : (t : ℝ) * (((j * q' : ℕ) : ℝ) * s / q) = ((t * j : ℤ) : ℝ) := by
        rw [hqR]; push_cast; field_simp
      rw [this, stdExp_intCast]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
    have h2 : (((j * q' : ℕ) : ℝ) * y₀ / q) = (j : ℝ) * y₀ / s := by
      rw [hqR]; push_cast; field_simp
    rw [h2, mul_comm]
  have hK : ∀ j : ℕ, Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-((j * q' : ℕ) : ℤ) * w) q =
      ∑ u : (ZMod q)ˣ,
        stdExp (-((j : ℝ) * ((w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ℝ)) / s) := by
    intro j
    rw [Int.kloostermanSum_eq_sum]
    refine sum_congr rfl fun u _ => ?_
    have : ((-((0 : ℕ) : ℤ) : ℤ) : ZMod q) * (u : ZMod q) +
        ((-((j * q' : ℕ) : ℤ) * w : ℤ) : ZMod q) * ((u⁻¹ : (ZMod q)ˣ) : ZMod q) =
        ((-((j * q' : ℕ) : ℤ) * w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ZMod q) := by
      push_cast
      rw [ZMod.natCast_zmod_val]; ring
    rw [this, ZMod.stdExpChar_intCast]
    congr 1
    rw [hqR]; push_cast; field_simp
  have hpt : ∀ (j : ℕ) (W : ℤ), stdExp ((j : ℝ) * y₀ / s) * stdExp (-((j : ℝ) * (W : ℝ)) / s) =
      stdExp ((j : ℝ) * ((y₀ - W : ℤ) : ℝ) / s) := by
    intro j W
    rw [← stdExp_add]; congr 1; push_cast; ring
  calc ∑ j ∈ range s, (∑ x ∈ X, stdExp (((0 : ℕ) : ℝ) * x / q)) *
        (∑ y ∈ (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]),
          stdExp (((j * q' : ℕ) : ℝ) * y / q)) *
        Int.kloostermanSum (-((0 : ℕ) : ℤ)) (-((j * q' : ℕ) : ℤ) * w) q
      = ∑ j ∈ range s, (X.card : ℂ) * T.card * ∑ u : (ZMod q)ˣ,
          stdExp ((j : ℝ) * ((y₀ - w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ℝ) / s) := by
        refine sum_congr rfl fun j _ => ?_
        rw [hE0, hF j, hK j, mul_sum, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← hpt]; ring
    _ = (X.card : ℂ) * T.card * ∑ u : (ZMod q)ˣ, ∑ j ∈ range s,
          stdExp ((j : ℝ) * ((y₀ - w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ) : ℤ) : ℝ) / s) := by
        rw [← mul_sum, sum_comm]
    _ = (X.card : ℂ) * T.card * ∑ u : (ZMod q)ˣ,
          (if (s : ℤ) ∣ (y₀ - w * (((u⁻¹ : (ZMod q)ˣ) : ZMod q).val : ℤ)) then (s : ℂ) else 0) := by
        congr 1; exact sum_congr rfl fun u _ => ortog_range hs _
    _ = (X.card : ℂ) * T.card * s * nUnid q s y₀ := by
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          conta_unidades ⟨q', by rw [hqd]⟩ hw y₀]
        ring

/-- Aritmética final da cota torcida. -/
theorem final_torc {s q τ g L ss sq : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hτ : 1 ≤ τ) (hg : 3 ≤ g)
    (hL : 0 ≤ L) (hss1 : 0 ≤ ss) (hss : ss ≤ s) (hsq : 1 ≤ sq) :
    2 * s + L / q + 2 * ss * τ ^ 2 * sq * g + τ ^ 2 * sq * g * (L + s + q * g) / q ≤
      8 * s * τ ^ 2 * sq * g ^ 2 * (1 + L / q) := by
  have hq0 : 0 < q := by linarith
  set P := s * τ ^ 2 * sq * g ^ 2 with hP
  have hτ2 : 1 ≤ τ ^ 2 := by nlinarith
  have hg2 : g ≤ g ^ 2 := by nlinarith
  have hA : 1 ≤ τ ^ 2 * sq := by nlinarith
  have hB : 1 ≤ τ ^ 2 * sq * g ^ 2 := by nlinarith
  have hP1 : s ≤ P := by rw [hP]; nlinarith
  have hLq : 0 ≤ L / q := div_nonneg hL hq0.le
  have h1 : 2 * s ≤ 2 * P := by linarith
  have h2 : L / q ≤ P * (L / q) := by
    have : 1 ≤ P := le_trans hs hP1
    nlinarith
  have h3 : 2 * ss * τ ^ 2 * sq * g ≤ 2 * P := by
    rw [hP]
    have : ss * (τ ^ 2 * sq * g) ≤ s * (τ ^ 2 * sq * g ^ 2) := by
      apply mul_le_mul hss _ (by positivity) (by linarith)
      have : τ ^ 2 * sq * g ≤ τ ^ 2 * sq * g ^ 2 := by
        apply mul_le_mul_of_nonneg_left hg2 (by positivity)
      exact this
    nlinarith
  have h4 : τ ^ 2 * sq * g * (L + s + q * g) / q =
      τ ^ 2 * sq * g * (L / q) + τ ^ 2 * sq * g * (s / q) + τ ^ 2 * sq * g ^ 2 := by
    field_simp; try ring
  have h5 : τ ^ 2 * sq * g * (L / q) ≤ P * (L / q) := by
    apply mul_le_mul_of_nonneg_right _ hLq
    rw [hP]
    have : τ ^ 2 * sq * g ≤ τ ^ 2 * sq * g ^ 2 := mul_le_mul_of_nonneg_left hg2 (by positivity)
    nlinarith
  have h6 : τ ^ 2 * sq * g * (s / q) ≤ P := by
    rw [hP]
    have hsq' : s / q ≤ s := div_le_self (by linarith) hq
    have : τ ^ 2 * sq * g ≤ τ ^ 2 * sq * g ^ 2 := mul_le_mul_of_nonneg_left hg2 (by positivity)
    calc τ ^ 2 * sq * g * (s / q) ≤ τ ^ 2 * sq * g ^ 2 * s := by
          apply mul_le_mul this hsq' (by positivity) (by positivity)
      _ = s * τ ^ 2 * sq * g ^ 2 := by ring
  have h7 : τ ^ 2 * sq * g ^ 2 ≤ P := by rw [hP]; nlinarith
  rw [h4]
  nlinarith

/-- **Contagem torcida na hipérbole modular**: para `q ≥ 1`, `s ∣ q`, `mdc(w, q) = 1`, caixa
`[α₁, β₁] × [α₂, β₂]` com `β₁ − α₁ ≤ q`:
`|#{x·y ≡ w (q), y ≡ y₀ (s)} − nUnid/q²·(β₁−α₁)(β₂−α₂)| ≤ Etorc q s (β₂ − α₂)`. -/
theorem hipTorc_cota {q s : ℕ} (hq : 1 ≤ q) (hs : 1 ≤ s) (hsq : s ∣ q) {w y₀ : ℤ}
    (hw : Int.gcd w q = 1)
    {α₁ β₁ α₂ β₂ : ℝ} (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂) (hl1 : β₁ - α₁ ≤ q) :
    |(hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℝ) -
        (nUnid q s y₀ : ℝ) / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤ Etorc q s (β₂ - α₂) := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨q', hqd⟩ := hsq
  have hq' : 1 ≤ q' := by
    rcases Nat.eq_zero_or_pos q' with h | h
    · rw [h, mul_zero] at hqd; omega
    · exact h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set X := Icc ⌈α₁⌉ ⌊β₁⌋ with hX
  set Yf := (Icc ⌈α₂⌉ ⌊β₂⌋).filter (fun y : ℤ => y ≡ y₀ [ZMOD s]) with hYf
  set T := Icc ⌈(α₂ - y₀) / s⌉ ⌊(β₂ - y₀) / s⌋ with hT
  set G : ℕ → ℕ → ℂ := fun a b => (∑ x ∈ X, stdExp ((a : ℝ) * x / q)) *
      (∑ y ∈ Yf, stdExp ((b : ℝ) * y / q)) * Int.kloostermanSum (-(a : ℤ)) (-(b : ℤ) * w) q
    with hG
  have hexp : (hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℂ) =
      (1 / (q : ℂ) ^ 2) * ∑ a ∈ range q, ∑ b ∈ range q, G a b := a1_expansao hq hw X Yf
  have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
    ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
  have hkey : ∀ f : ℕ → ℂ, ∑ a ∈ range q, f a = f 0 + ∑ a ∈ Icc 1 (q - 1), f a := by
    intro f; rw [hrange, sum_insert (by simp)]
  have hB0 : (range q).filter (fun b => q' ∣ b) = (range s).image (fun j => j * q') := by
    rw [hqd]; exact B0_imagem hq'
  have hmain : ∑ b ∈ (range q).filter (fun b => q' ∣ b), G 0 b =
      (X.card : ℂ) * T.card * s * nUnid q s y₀ := by
    rw [hB0, sum_image (by intro j₁ _ j₂ _ h; exact Nat.eq_of_mul_eq_mul_right hq' h)]
    exact soma_B0 hs hq' hqd hw y₀ X α₂ β₂
  set R1 := ∑ b ∈ (range q).filter (fun b => ¬ q' ∣ b), G 0 b with hR1
  set R2 := ∑ a ∈ Icc 1 (q - 1), ∑ b ∈ range q, G a b with hR2
  have hsplit : ∑ a ∈ range q, ∑ b ∈ range q, G a b =
      (X.card : ℂ) * T.card * s * nUnid q s y₀ + R1 + R2 := by
    rw [hkey (fun a => ∑ b ∈ range q, G a b), ← sum_filter_add_sum_filter_not (range q)
      (fun b => q' ∣ b), hmain]
  -- cotas
  have hR1b : ‖R1‖ ≤ 2 * (q : ℝ) ^ 2 * Real.sqrt s * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q *
      (2 * Real.log q + 3) := cota_R1 hq hs hq' hqd hw y₀ h2 hl1
  have hR2b : ‖R2‖ ≤ (q : ℝ) * (q.divisors.card : ℝ) ^ 2 * Real.sqrt q * (2 * Real.log q + 3) *
      ((β₂ - α₂) + s + q * (2 * Real.log q + 3)) := cota_R2 hq hs hq' hqd w y₀ h2 hl1
  -- termo principal
  set N : ℝ := (nUnid q s y₀ : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  have hNq : N ≤ q := by
    rw [hN]; unfold nUnid
    exact_mod_cast (card_filter_le _ _).trans (by simp)
  have hXc : |(X.card : ℝ) - (β₁ - α₁)| ≤ 1 := Int.abs_card_Icc_ceil_floor_sub_le h1
  have hXq : (X.card : ℝ) ≤ q + 1 := by exact_mod_cast Int.card_Icc_ceil_floor_le_add_one hl1
  have hTc : |(T.card : ℝ) - (β₂ - α₂) / s| ≤ 1 := by
    have hab : (α₂ - y₀) / s ≤ (β₂ - y₀) / s := by
      apply div_le_div_of_nonneg_right _ hs0.le; linarith
    have := Int.abs_card_Icc_ceil_floor_sub_le hab
    have he : (β₂ - y₀) / s - (α₂ - y₀) / s = (β₂ - α₂) / s := by ring
    rwa [he] at this
  have hdiff : |(X.card : ℝ) * T.card * s * N / (q : ℝ) ^ 2 -
      N / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂)| ≤ 2 * s + (β₂ - α₂) / q := by
    have hid : (X.card : ℝ) * T.card * s * N / (q : ℝ) ^ 2 -
        N / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂) =
        N / (q : ℝ) ^ 2 * ((s * X.card) * ((T.card : ℝ) - (β₂ - α₂) / s) +
          (β₂ - α₂) * ((X.card : ℝ) - (β₁ - α₁))) := by
      field_simp; ring
    rw [hid, abs_mul, abs_of_nonneg (by positivity)]
    have hin : |(s * X.card) * ((T.card : ℝ) - (β₂ - α₂) / s) +
        (β₂ - α₂) * ((X.card : ℝ) - (β₁ - α₁))| ≤ s * (q + 1) + (β₂ - α₂) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul ((s : ℝ) * X.card), abs_mul (β₂ - α₂), abs_of_nonneg (by positivity : (0 : ℝ) ≤ s * X.card),
        abs_of_nonneg (by linarith : (0 : ℝ) ≤ β₂ - α₂)]
      have : (s : ℝ) * X.card ≤ s * (q + 1) := mul_le_mul_of_nonneg_left hXq hs0.le
      have hpos : (0 : ℝ) ≤ s * X.card := by positivity
      nlinarith [abs_nonneg ((T.card : ℝ) - (β₂ - α₂) / s),
        abs_nonneg ((X.card : ℝ) - (β₁ - α₁))]
    calc N / (q : ℝ) ^ 2 * |(s * X.card) * ((T.card : ℝ) - (β₂ - α₂) / s) +
          (β₂ - α₂) * ((X.card : ℝ) - (β₁ - α₁))|
        ≤ q / (q : ℝ) ^ 2 * (s * (q + 1) + (β₂ - α₂)) := by
          gcongr
      _ = s + s / q + (β₂ - α₂) / q := by field_simp; try ring
      _ ≤ 2 * s + (β₂ - α₂) / q := by
          have : (s : ℝ) / q ≤ s := div_le_self hs0.le (by exact_mod_cast hq)
          linarith
  -- combinação
  set Mt : ℝ := N / (q : ℝ) ^ 2 * (β₁ - α₁) * (β₂ - α₂) with hMt
  set Me : ℝ := (X.card : ℝ) * T.card * s * N / (q : ℝ) ^ 2 with hMe
  have hC : ((hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℝ) : ℂ) - (Mt : ℂ) =
      ((Me - Mt : ℝ) : ℂ) + (1 / (q : ℂ) ^ 2) * R1 + (1 / (q : ℂ) ^ 2) * R2 := by
    have : ((hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℝ) : ℂ) = (hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℂ) := by
      push_cast; rfl
    rw [this, hexp, hsplit, hMe, hN]
    push_cast; ring
  have hnorm : |(hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℝ) - Mt| ≤
      |Me - Mt| + 1 / (q : ℝ) ^ 2 * ‖R1‖ + 1 / (q : ℝ) ^ 2 * ‖R2‖ := by
    have e1 : |(hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℝ) - Mt| =
        ‖((hipTorc q s w y₀ α₁ β₁ α₂ β₂ : ℝ) : ℂ) - (Mt : ℂ)‖ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [e1, hC]
    have hq2 : ‖(1 / (q : ℂ) ^ 2)‖ = 1 / (q : ℝ) ^ 2 := by
      rw [one_div, norm_inv, norm_pow, Complex.norm_natCast, one_div]
    calc ‖((Me - Mt : ℝ) : ℂ) + (1 / (q : ℂ) ^ 2) * R1 + (1 / (q : ℂ) ^ 2) * R2‖
        ≤ ‖((Me - Mt : ℝ) : ℂ)‖ + ‖(1 / (q : ℂ) ^ 2) * R1‖ + ‖(1 / (q : ℂ) ^ 2) * R2‖ :=
          norm_add₃_le
      _ = |Me - Mt| + 1 / (q : ℝ) ^ 2 * ‖R1‖ + 1 / (q : ℝ) ^ 2 * ‖R2‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, hq2]
  -- cotas finais
  set τ : ℝ := (q.divisors.card : ℝ) with hτ
  set g : ℝ := 2 * Real.log q + 3 with hg
  have hτ1 : 1 ≤ τ := by
    rw [hτ]; exact_mod_cast Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hg3 : 3 ≤ g := by
    rw [hg]; have := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq); linarith
  have hsq1 : 1 ≤ Real.sqrt q := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hss : Real.sqrt s ≤ s := by
    have h1s : (1 : ℝ) ≤ s := by exact_mod_cast hs
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
  have hT1 : 1 / (q : ℝ) ^ 2 * ‖R1‖ ≤ 2 * Real.sqrt s * τ ^ 2 * Real.sqrt q * g := by
    calc 1 / (q : ℝ) ^ 2 * ‖R1‖ ≤ 1 / (q : ℝ) ^ 2 *
          (2 * (q : ℝ) ^ 2 * Real.sqrt s * τ ^ 2 * Real.sqrt q * g) := by gcongr
      _ = 2 * Real.sqrt s * τ ^ 2 * Real.sqrt q * g := by field_simp
  have hT2 : 1 / (q : ℝ) ^ 2 * ‖R2‖ ≤ τ ^ 2 * Real.sqrt q * g * ((β₂ - α₂) + s + q * g) / q := by
    calc 1 / (q : ℝ) ^ 2 * ‖R2‖ ≤ 1 / (q : ℝ) ^ 2 *
          ((q : ℝ) * τ ^ 2 * Real.sqrt q * g * ((β₂ - α₂) + s + q * g)) := by gcongr
      _ = τ ^ 2 * Real.sqrt q * g * ((β₂ - α₂) + s + q * g) / q := by field_simp
  have hfin := final_torc (s := (s : ℝ)) (q := (q : ℝ)) (by exact_mod_cast hs)
    (by exact_mod_cast hq) hτ1 hg3 (by linarith : (0 : ℝ) ≤ β₂ - α₂)
    (Real.sqrt_nonneg _) hss hsq1
  unfold Etorc
  rw [← hτ, ← hg]
  have hmt : |Me - Mt| ≤ 2 * s + (β₂ - α₂) / q := hdiff
  linarith [hnorm, hmt, hT1, hT2, hfin]

end H1Lichtman

#print axioms H1Lichtman.a1_expansao
#print axioms H1Lichtman.hipTorc_cota
