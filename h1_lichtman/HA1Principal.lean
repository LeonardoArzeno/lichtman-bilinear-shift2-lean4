/-
# Lema A.1 de Lü–Wang–Wu, parte 3: o termo principal   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "podemos tentar formalizar o lema A.1?" — "o Lema A.1 de Lü–Wang–Wu";
  "continue até terminar". Terceiro passo: o termo principal da soma em u, com a constante 6/π²
  e o fator 1/|SL₂(ℤ/Sℤ)|.

DEFINIÇÕES
  termoK S ℓ = μ(ℓ)/ℓ² se mdc(ℓ, S) = 1, e 0 caso contrário;  kappaS S = Σ_ℓ termoK S ℓ.
  rhoS S u   = Σ_{ℓ | u, mdc(ℓ, S) = 1} μ(ℓ)/ℓ.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `kappa_um` : κ_1 = 6/π².
  * `kappa_passo` : se p é primo e mdc(p, S') = 1, então κ_{S'} = κ_{pS'}·(1 − 1/p²).
  * `kappa_prod` : para um conjunto finito de primos ps, κ_{∏ p}·∏_{p∈ps}(1 − 1/p²) = 6/π².
  * `card_SL_kappa` : (6/π²)/|SL₂(ℤ/Sℤ)| = κ_S/S³ para S = ∏_{p∈ps} p.
  * `soma_moebius_div`, `conta_classe_mod`, `conta_PA_div`, `conta_PA_vazio`, `nUnid_formula` :
      nUnid m s y = (m/s)·Σ_{ℓ | m, mdc(ℓ, s) = 1} μ(ℓ)/ℓ  (s | m, mdc(y, s) = 1).
  * `nUnid_eq` : nUnid(u·S₁, S₁, y) = u·ρ_S(u) para S₁ = mdc(u, S), mdc(y, S₁) = 1.
  * `tsum_inv_desloc_le`, `cauda_kappa` : |κ_S − Σ_{ℓ≤L} termoK S ℓ| ≤ 1/L.
  * `conta_N` : |#{u ≤ 16A : u/A ∈ [a₁, b₁], u ≡ u₀ (mod S), ℓ | u} − (b₁ − a₁)A/(ℓS)| ≤ 1
    (mdc(ℓ, S) = 1).
  * `soma_rho` : para A ≥ 1, 1 ≤ a₁ ≤ b₁ ≤ 16,
      |Σ_{u ≤ 16A, u/A ∈ [a₁, b₁], u ≡ u₀ (mod S)} ρ_S(u) − (b₁ − a₁)·A·κ_S/S| ≤ 3 + log(16A).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * Σ μ(n)/n² = 6/π² é `PaperLib.ArithmeticFunction.hasSum_moebius_div_sq` (PaperLib, commit
    73c76b4, módulo NumberTheory/ArithmeticFunction/HyperbolaMethod, compilado aqui);
    |SL₂(ℤ/Sℤ)| = S·∏(p² − 1) é `card_SL_Sps` (H13LemaA1); a soma harmônica é
    `Nat.sum_Icc_inv_le_log_add_one` (PaperLib). `tsum_inv_desloc_le` copia uma prova privada da
    PaperLib (Farey/TotientAsymptotics).
-/
import HA1Mudanca
import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. A constante κ_S = Σ_{(ℓ,S)=1} μ(ℓ)/ℓ² -/

/-- Termo de κ_S. -/
noncomputable def termoK (S ℓ : ℕ) : ℝ :=
  if Nat.Coprime ℓ S then (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ : ℝ) ^ 2 else 0

theorem abs_termoK (S ℓ : ℕ) : |termoK S ℓ| ≤ 1 / (ℓ : ℝ) ^ 2 := by
  unfold termoK
  split_ifs
  · rw [abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (ℓ : ℝ) ^ 2)]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have := ArithmeticFunction.abs_moebius_le_one (n := ℓ)
    exact_mod_cast this
  · simp only [abs_zero]; positivity

theorem somavel_termoK (S : ℕ) : Summable (termoK S) := by
  refine Summable.of_norm_bounded (g := fun ℓ : ℕ => 1 / (ℓ : ℝ) ^ 2) ?_ ?_
  · exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  · intro ℓ; rw [Real.norm_eq_abs]; exact abs_termoK S ℓ

/-- κ_S. -/
noncomputable def kappaS (S : ℕ) : ℝ := ∑' ℓ, termoK S ℓ

theorem kappa_um : kappaS 1 = 6 / Real.pi ^ 2 := by
  have h := PaperLib.ArithmeticFunction.hasSum_moebius_div_sq
  unfold kappaS
  rw [← h.tsum_eq]
  congr 1
  funext ℓ
  simp [termoK]

/-- Passo: retirar um primo `p ∤ S'`. -/
theorem kappa_passo {p S' : ℕ} (hp : p.Prime) (hpS : Nat.Coprime p S') :
    kappaS S' = kappaS (p * S') * (1 - 1 / (p : ℝ) ^ 2) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  set h : ℕ → ℝ := fun ℓ => if p ∣ ℓ then termoK S' ℓ else 0 with hh
  have hA : termoK S' = fun ℓ => termoK (p * S') ℓ + h ℓ := by
    funext ℓ
    simp only [hh]
    by_cases hd : p ∣ ℓ
    · rw [if_pos hd]
      have : ¬ Nat.Coprime ℓ (p * S') := by
        intro hc
        have := Nat.Coprime.coprime_dvd_right (dvd_mul_right p S') hc
        exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this.symm hd)
      simp [termoK, this]
    · rw [if_neg hd, add_zero]
      have hcp : Nat.Coprime ℓ p := (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hd))
      have : Nat.Coprime ℓ (p * S') ↔ Nat.Coprime ℓ S' := by
        constructor
        · intro hc; exact Nat.Coprime.coprime_dvd_right (dvd_mul_left S' p) hc
        · intro hc; exact Nat.Coprime.mul_right hcp hc
      simp only [termoK, this]
  have hB : HasSum h (-(1 / (p : ℝ) ^ 2) * kappaS (p * S')) := by
    have hinj : Function.Injective (fun m : ℕ => p * m) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left hp.pos hab
    have hzero : ∀ x ∉ Set.range (fun m : ℕ => p * m), h x = 0 := by
      intro x hx
      simp only [hh]
      rw [if_neg]
      rintro ⟨m, rfl⟩
      exact hx ⟨m, rfl⟩
    rw [← hinj.hasSum_iff hzero]
    have hcomp : (h ∘ fun m : ℕ => p * m) = fun m => -(1 / (p : ℝ) ^ 2) * termoK (p * S') m := by
      funext m
      simp only [Function.comp, hh, if_pos (dvd_mul_right p m)]
      by_cases hm : p ∣ m
      · -- os dois lados são 0
        have h1 : ¬ Nat.Coprime m (p * S') := by
          intro hc
          have := Nat.Coprime.coprime_dvd_right (dvd_mul_right p S') hc
          exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this.symm hm)
        have h2 : ArithmeticFunction.moebius (p * m) = 0 := by
          apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          intro hsq
          obtain ⟨k, rfl⟩ := hm
          have : p * p ∣ p * (p * k) := ⟨k, by ring⟩
          exact hp.one_lt.ne' (Nat.isUnit_iff.mp (hsq p this))
        simp [termoK, h1, h2]
      · have hcpm : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
        have hmu : (ArithmeticFunction.moebius (p * m) : ℝ) = -(ArithmeticFunction.moebius m : ℝ) := by
          rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcpm,
            ArithmeticFunction.moebius_apply_prime hp]
          push_cast; ring
        have hc1 : Nat.Coprime (p * m) S' ↔ Nat.Coprime m (p * S') := by
          constructor
          · intro hc
            exact Nat.Coprime.mul_right (Nat.coprime_comm.mp hcpm)
              (Nat.Coprime.coprime_dvd_left (dvd_mul_left m p) hc)
          · intro hc
            exact Nat.coprime_mul_iff_left.mpr ⟨hpS, Nat.Coprime.coprime_dvd_right (dvd_mul_left S' p) hc⟩
        simp only [termoK, hc1]
        split_ifs
        · rw [hmu]; push_cast; field_simp
        · ring
    rw [hcomp]
    exact ((somavel_termoK (p * S')).hasSum).mul_left _
  have hsum : HasSum (termoK S') (kappaS (p * S') + -(1 / (p : ℝ) ^ 2) * kappaS (p * S')) := by
    rw [hA]
    exact ((somavel_termoK (p * S')).hasSum).add hB
  unfold kappaS at hsum ⊢
  rw [hsum.tsum_eq]
  ring

/-- `κ_S · ∏_{p | S} (1 − p⁻²) = 6/π²` (S = produto de primos distintos). -/
theorem kappa_prod {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    kappaS (∏ p ∈ ps, p) * ∏ p ∈ ps, (1 - 1 / (p : ℝ) ^ 2) = 6 / Real.pi ^ 2 := by
  induction ps using Finset.induction_on with
  | empty => simp [kappa_um]
  | insert p ps hp ih =>
    have hpp : p.Prime := hps p (mem_insert_self p ps)
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ ps, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      have hq' := hps' q hq
      rw [Nat.coprime_primes hpp hq']
      rintro rfl; exact hp hq
    rw [prod_insert hp, prod_insert hp]
    have := kappa_passo hpp hcop
    rw [← ih hps', this]
    ring

/-- Fórmula de |SL₂(ℤ/Sℤ)| em termos de κ_S. -/
theorem card_SL_kappa {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    [∀ i : ps, NeZero (i : ℕ)] :
    (6 / Real.pi ^ 2) /
        (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps))) : ℝ) =
      kappaS (Sps ps) / (Sps ps : ℝ) ^ 3 := by
  rw [card_SL_Sps hps]
  have hS : (Sps ps : ℕ) = ∏ p ∈ ps, p := by
    unfold Sps; exact prod_coe_sort ps (fun i => i)
  have hprod : ((∏ i : ps, ((i : ℕ) * (i : ℕ) - 1) : ℕ) : ℝ) =
      ((∏ p ∈ ps, p : ℕ) : ℝ) ^ 2 * ∏ p ∈ ps, (1 - 1 / (p : ℝ) ^ 2) := by
    rw [prod_coe_sort ps (fun i => i * i - 1)]
    push_cast
    rw [← prod_pow, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp1 : 1 ≤ p * p := Nat.one_le_iff_ne_zero.mpr (by
      have := (hps p hp).pos; positivity)
    rw [Nat.cast_sub hp1]
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hps p hp).ne_zero
    push_cast
    field_simp
  have hk := kappa_prod hps
  have hS0 : ((∏ p ∈ ps, p : ℕ) : ℝ) ≠ 0 := by
    rw [← hS]; exact_mod_cast NeZero.ne (Sps ps)
  have hP0 : ∏ p ∈ ps, (1 - 1 / (p : ℝ) ^ 2) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hk
    have : (0 : ℝ) < 6 / Real.pi ^ 2 := by positivity
    linarith
  rw [Nat.cast_mul, hprod, hS]
  rw [← hk]
  field_simp
  try ring


/-! ## 2. Möbius: nUnid = u·ρ_S(u) -/

/-- ρ_S(u) = Σ_{ℓ | u, mdc(ℓ, S) = 1} μ(ℓ)/ℓ. -/
noncomputable def rhoS (S u : ℕ) : ℝ :=
  ∑ ℓ ∈ u.divisors.filter (fun ℓ => Nat.Coprime ℓ S), (ArithmeticFunction.moebius ℓ : ℝ) / ℓ

theorem soma_moebius_div (n : ℕ) :
    ∑ ℓ ∈ n.divisors, (ArithmeticFunction.moebius ℓ : ℝ) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (Int.cast : ℤ → ℝ) h
  push_cast at h'
  rw [h']

/-- Contagem de uma classe residual em `range (k·s)`. -/
theorem conta_classe_mod {s : ℕ} (hs : 1 ≤ s) (k : ℕ) (c : ℤ) :
    ((range (k * s)).filter fun t : ℕ => (t : ℤ) ≡ c [ZMOD s]).card = k := by
  have hs0 : (s : ℤ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hr0 : 0 ≤ c % s := Int.emod_nonneg c hs0
  have hrs : c % s < s := Int.emod_lt_of_pos c (by exact_mod_cast hs)
  set r := (c % (s : ℤ)).toNat with hr
  have hrlt : r < s := by
    have : ((r : ℕ) : ℤ) = c % s := by rw [hr]; exact Int.toNat_of_nonneg hr0
    omega
  have key : ∀ t : ℕ, ((t : ℤ) ≡ c [ZMOD s] ↔ t % s = r) := by
    intro t
    have e : ((t % s : ℕ) : ℤ) = (t : ℤ) % (s : ℤ) := Int.natCast_mod t s
    have e2 : ((r : ℕ) : ℤ) = c % s := by rw [hr]; exact Int.toNat_of_nonneg hr0
    unfold Int.ModEq
    rw [← e, ← e2]
    exact Int.natCast_inj
  rw [filter_congr (fun t _ => key t)]
  have h := soma_mod (fun r' => if r' = r then (1 : ℝ) else 0) k s
  rw [sum_ite_eq' (range s) r (fun _ => (1 : ℝ))] at h
  simp only [mem_range, hrlt, ↓reduceIte, mul_one] at h
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

/-- Os `z < m` com `z ≡ y (mod s)` e `ℓ | z`, para `mdc(ℓ, s) = 1` e `ℓ·s | m`. -/
theorem conta_PA_div {m s ℓ : ℕ} (hs : 1 ≤ s) (hℓ : 1 ≤ ℓ) (hℓs : ℓ * s ∣ m)
    (hcop : Nat.Coprime ℓ s) (y : ℤ) :
    ((range m).filter fun z : ℕ => (z : ℤ) ≡ y [ZMOD s] ∧ ℓ ∣ z).card = m / (ℓ * s) := by
  obtain ⟨k, hk⟩ := hℓs
  have hpos : 0 < ℓ * s := Nat.mul_pos (by omega) (by omega)
  have hmk : m / (ℓ * s) = k := by rw [hk]; exact Nat.mul_div_cancel_left k hpos
  rw [hmk]
  -- inverso de ℓ módulo s
  have hgcd : Int.gcd (ℓ : ℤ) (s : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  have hb := Int.gcd_eq_gcd_ab (ℓ : ℤ) (s : ℤ)
  rw [hgcd] at hb
  set a := Int.gcdA (ℓ : ℤ) (s : ℤ)
  set b := Int.gcdB (ℓ : ℤ) (s : ℤ)
  have hla : (a : ℤ) * ℓ ≡ 1 [ZMOD s] := by
    apply Int.modEq_iff_dvd.mpr; exact ⟨b, by push_cast at hb; linarith⟩
  have heq : ((range m).filter fun z : ℕ => (z : ℤ) ≡ y [ZMOD s] ∧ ℓ ∣ z) =
      ((range (k * s)).filter fun t : ℕ => (t : ℤ) ≡ a * y [ZMOD s]).image (fun t => ℓ * t) := by
    ext z
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hz, hzy, t, rfl⟩
      refine ⟨t, ⟨?_, ?_⟩, rfl⟩
      · rw [hk] at hz
        have : ℓ * t < ℓ * (s * k) := by rw [mul_assoc] at hz; linarith [hz]
        have := Nat.lt_of_mul_lt_mul_left this
        linarith [this, show s * k = k * s from mul_comm s k]
      · have h1 : (a : ℤ) * (ℓ * t) ≡ a * y [ZMOD s] := by
          push_cast at hzy; exact hzy.mul_left _
        have h2 : (a : ℤ) * (ℓ * t) ≡ t [ZMOD s] := by
          have := hla.mul_right (t : ℤ)
          rw [one_mul] at this
          calc (a : ℤ) * (ℓ * t) = (a * ℓ) * t := by ring
            _ ≡ t [ZMOD s] := this
        exact h2.symm.trans h1
    · rintro ⟨t, ⟨ht, hty⟩, rfl⟩
      refine ⟨?_, ?_, dvd_mul_right ℓ t⟩
      · rw [hk]
        have : ℓ * t < ℓ * (k * s) := Nat.mul_lt_mul_of_pos_left ht (by omega)
        calc ℓ * t < ℓ * (k * s) := this
          _ = ℓ * s * k := by ring
      · push_cast
        have h1 : (ℓ : ℤ) * t ≡ ℓ * (a * y) [ZMOD s] := hty.mul_left _
        have h2 : (ℓ : ℤ) * (a * y) ≡ y [ZMOD s] := by
          have := hla.mul_right y
          rw [one_mul] at this
          calc (ℓ : ℤ) * (a * y) = (a * ℓ) * y := by ring
            _ ≡ y [ZMOD s] := this
        exact h1.trans h2
  rw [heq, card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left (by omega) h)]
  exact conta_classe_mod hs k _

/-- Se `mdc(ℓ, s) > 1` e `mdc(y, s) = 1`, não há `z ≡ y (mod s)` com `ℓ | z`. -/
theorem conta_PA_vazio {m s ℓ : ℕ} (hcop : ¬ Nat.Coprime ℓ s) {y : ℤ} (hy : Int.gcd y s = 1) :
    ((range m).filter fun z : ℕ => (z : ℤ) ≡ y [ZMOD s] ∧ ℓ ∣ z).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro z - ⟨hzy, hdvd⟩
  apply hcop
  set d := Nat.gcd ℓ s
  have hd1 : (d : ℤ) ∣ z := Int.natCast_dvd_natCast.mpr ((Nat.gcd_dvd_left ℓ s).trans hdvd)
  have hd2 : (d : ℤ) ∣ s := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right ℓ s)
  have hd3 : (d : ℤ) ∣ y - z := hd2.trans (Int.ModEq.dvd hzy)
  have hdy : (d : ℤ) ∣ y := by
    have : y = (y - z) + z := by ring
    rw [this]; exact dvd_add hd3 hd1
  have : (d : ℤ) ∣ (Int.gcd y s : ℤ) := Int.dvd_coe_gcd hdy hd2
  rw [hy] at this
  have := Int.eq_one_of_dvd_one (by positivity) this
  exact_mod_cast this

/-- nUnid por Möbius. -/
theorem nUnid_formula {m s : ℕ} (hm : 1 ≤ m) (hs : 1 ≤ s) (hsm : s ∣ m) {y : ℤ}
    (hy : Int.gcd y s = 1) :
    (nUnid m s y : ℝ) = ((m / s : ℕ) : ℝ) *
      ∑ ℓ ∈ m.divisors.filter (fun ℓ => Nat.Coprime ℓ s), (ArithmeticFunction.moebius ℓ : ℝ) / ℓ := by
  unfold nUnid
  set F := (range m).filter (fun z : ℕ => (z : ℤ) ≡ y [ZMOD s]) with hF
  have h1 : ((range m).filter fun y' : ℕ => Nat.Coprime y' m ∧ (y' : ℤ) ≡ y [ZMOD s]) =
      F.filter (fun z => Nat.Coprime z m) := by
    rw [hF, filter_filter]; exact filter_congr (fun z _ => And.comm)
  rw [h1, card_filter, Nat.cast_sum]
  have h2 : ∀ z ∈ F, (((if Nat.Coprime z m then 1 else 0 : ℕ)) : ℝ) =
      ∑ ℓ ∈ m.divisors, (if ℓ ∣ z then (ArithmeticFunction.moebius ℓ : ℝ) else 0) := by
    intro z _
    rw [← sum_filter]
    have hdiv : m.divisors.filter (fun ℓ => ℓ ∣ z) = (Nat.gcd z m).divisors := by
      ext ℓ
      simp only [mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨⟨h2, h1⟩, Nat.gcd_ne_zero_right (by omega)⟩
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, by omega⟩, h1⟩
    rw [hdiv, soma_moebius_div]
    simp [Nat.Coprime]
  rw [sum_congr rfl h2, sum_comm]
  have h3 : ∀ ℓ ∈ m.divisors, (∑ z ∈ F, (if ℓ ∣ z then (ArithmeticFunction.moebius ℓ : ℝ) else 0)) =
      (if Nat.Coprime ℓ s then ((m / s : ℕ) : ℝ) * ((ArithmeticFunction.moebius ℓ : ℝ) / ℓ)
        else 0) := by
    intro ℓ hℓ
    have hℓm : ℓ ∣ m := Nat.dvd_of_mem_divisors hℓ
    have hℓ1 : 1 ≤ ℓ := Nat.pos_of_mem_divisors hℓ
    rw [← sum_filter, sum_const, nsmul_eq_mul, hF, filter_filter]
    split_ifs with hc
    · have hls : ℓ * s ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd hc hℓm hsm
      rw [conta_PA_div hs hℓ1 hls hc y]
      obtain ⟨k, hk⟩ := hls
      have hpos : 0 < ℓ * s := Nat.mul_pos (by omega) (by omega)
      rw [hk, Nat.mul_div_cancel_left k hpos,
        show ℓ * s * k = s * (ℓ * k) by ring, Nat.mul_div_cancel_left _ (by omega : 0 < s)]
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
    · rw [conta_PA_vazio hc hy]; simp
  rw [sum_congr rfl h3, ← sum_filter, mul_sum]

/-- **nUnid = u·ρ_S(u)** para o módulo `u·mdc(u, S)`. -/
theorem nUnid_eq {u S : ℕ} (hu : 1 ≤ u) (hS : 1 ≤ S) {y : ℤ}
    (hy : Int.gcd y (Nat.gcd u S) = 1) :
    (nUnid (u * Nat.gcd u S) (Nat.gcd u S) y : ℝ) = u * rhoS S u := by
  have hS1 : 1 ≤ Nat.gcd u S := Nat.gcd_pos_of_pos_left _ (by omega)
  rw [nUnid_formula (by nlinarith) hS1 (Dvd.intro_left u rfl) hy,
    Nat.mul_div_cancel _ (by omega : 0 < Nat.gcd u S)]
  congr 1
  unfold rhoS
  apply sum_congr _ (fun _ _ => rfl)
  ext ℓ
  simp only [mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hc⟩
    have hdu : ℓ ∣ u := hc.dvd_of_dvd_mul_right hd
    refine ⟨⟨hdu, by omega⟩, ?_⟩
    -- mdc(ℓ, S) | mdc(u, S) e mdc(ℓ, mdc(u,S)) = 1
    have h1 : Nat.gcd ℓ S ∣ Nat.gcd u S := Nat.gcd_dvd_gcd_of_dvd_left S hdu
    have h2 : Nat.gcd ℓ S ∣ ℓ := Nat.gcd_dvd_left ℓ S
    have h3 := Nat.dvd_gcd h2 h1
    rw [hc] at h3
    exact Nat.dvd_one.mp h3
  · rintro ⟨⟨hdu, _⟩, hc⟩
    refine ⟨⟨Dvd.dvd.mul_right hdu _, by positivity⟩, ?_⟩
    exact Nat.Coprime.coprime_dvd_right (Nat.gcd_dvd_right u S) hc

/-! ## 3. A soma de ρ_S(u) sobre a progressão -/

theorem tsum_inv_desloc_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
  have hstep : ∀ k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 ≤
      1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := by
    intro k
    have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by
      push_cast; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith
    have heq1 : ((k + (N + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have heq2 : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [heq1, heq2, div_sub_div _ _ hpos1.ne' (by linarith), one_mul, mul_one,
      add_sub_cancel_left]
    exact one_div_le_one_div_of_le (mul_pos hpos1 (by linarith)) (by nlinarith)
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range M, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + M : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun k ↦ 1 / ((N + k : ℕ) : ℝ)) M
    _ ≤ 1 / (N : ℝ) := by
        have hpos : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
        simp only [Nat.add_zero]
        linarith

/-- Cauda de κ_S. -/
theorem cauda_kappa (S : ℕ) {L : ℕ} (hL : 1 ≤ L) :
    |kappaS S - ∑ ℓ ∈ Icc 1 L, termoK S ℓ| ≤ 1 / (L : ℝ) := by
  have hsum := (somavel_termoK S).sum_add_tsum_nat_add (L + 1)
  have h0 : termoK S 0 = 0 := by simp [termoK]
  have hr : ∑ ℓ ∈ range (L + 1), termoK S ℓ = ∑ ℓ ∈ Icc 1 L, termoK S ℓ := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le L),
      Finset.sum_insert (by simp), h0, zero_add]
    simp
  unfold kappaS
  rw [← hsum, hr, add_sub_cancel_left]
  have hg : Summable (fun k : ℕ => (1 : ℝ) / ((k + (L + 1) : ℕ) : ℝ) ^ 2) := by
    have := (summable_nat_add_iff (L + 1)).mpr
      (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
    simpa using this
  have hf : Summable (fun k : ℕ => ‖termoK S (k + (L + 1))‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hg
    rw [Real.norm_eq_abs]
    have := abs_termoK S (k + (L + 1))
    simpa using this
  calc |∑' k, termoK S (k + (L + 1))| = ‖∑' k, termoK S (k + (L + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k, ‖termoK S (k + (L + 1))‖ := norm_tsum_le_tsum_norm hf
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (L + 1) : ℕ) : ℝ) ^ 2 := by
        refine hf.tsum_le_tsum (fun k => ?_) hg
        rw [Real.norm_eq_abs]
        have := abs_termoK S (k + (L + 1))
        simpa using this
    _ ≤ 1 / (L : ℝ) := tsum_inv_desloc_le hL


/-- Contagem dos `u ≡ u₀ (mod S)`, `ℓ | u`, `u/A ∈ [a₁, b₁]`. -/
theorem conta_N {S ℓ : ℕ} [NeZero S] (hℓ : 1 ≤ ℓ) (hcop : Nat.Coprime ℓ S) (u₀ : ZMod S)
    {A a₁ b₁ : ℝ} (hA : 1 ≤ A) (ha₁ : 1 ≤ a₁) (hab : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16) :
    |((((Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => (a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁) ∧
        (u : ZMod S) = u₀)).filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S)| ≤ 1 := by
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hA0 : 0 < A := by linarith
  have hgcd : Int.gcd (ℓ : ℤ) (S : ℤ) = 1 := by rw [Int.gcd_natCast_natCast]; exact hcop
  have hb := Int.gcd_eq_gcd_ab (ℓ : ℤ) (S : ℤ)
  rw [hgcd] at hb
  set a := Int.gcdA (ℓ : ℤ) (S : ℤ)
  set b := Int.gcdB (ℓ : ℤ) (S : ℤ)
  set r : ℤ := (u₀.val : ℤ) * ℓ * a with hr
  have hcopZ : ((ℓ : ℤ)).natAbs.Coprime ((S : ℤ)).natAbs := by simpa using hcop
  have h1r : r ≡ 0 [ZMOD ℓ] := Int.modEq_zero_iff_dvd.mpr ⟨u₀.val * a, by rw [hr]; ring⟩
  have h2r : r ≡ (u₀.val : ℤ) [ZMOD S] := by
    apply Int.modEq_iff_dvd.mpr
    refine ⟨u₀.val * b, ?_⟩
    rw [hr]; push_cast at hb; linear_combination (u₀.val : ℤ) * hb
  have key : ∀ z : ℤ, (z ≡ r [ZMOD ((ℓ * S : ℕ) : ℤ)] ↔
      (ℓ : ℤ) ∣ z ∧ z ≡ (u₀.val : ℤ) [ZMOD S]) := by
    intro z
    rw [show ((ℓ * S : ℕ) : ℤ) = (ℓ : ℤ) * S by push_cast; ring,
      ← Int.modEq_and_modEq_iff_modEq_mul hcopZ]
    constructor
    · rintro ⟨hz1, hz2⟩
      exact ⟨Int.modEq_zero_iff_dvd.mp (hz1.trans h1r), hz2.trans h2r⟩
    · rintro ⟨hz1, hz2⟩
      exact ⟨(Int.modEq_zero_iff_dvd.mpr hz1).trans h1r.symm, hz2.trans h2r.symm⟩
  have hcard : (((Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => (a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁) ∧
        (u : ZMod S) = u₀)).filter (fun u => ℓ ∣ u)).card =
      ((Icc ⌈a₁ * A⌉ ⌊b₁ * A⌋).filter (fun z : ℤ => z ≡ r [ZMOD ((ℓ * S : ℕ) : ℤ)])).card := by
    refine card_nbij' (fun u => (u : ℤ)) (fun z => z.toNat) ?_ ?_ ?_ ?_
    · intro u hu
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hu ⊢
      obtain ⟨⟨⟨hu1, huL⟩, ⟨h1, h2⟩, h3⟩, h4⟩ := hu
      refine ⟨⟨?_, ?_⟩, (key _).mpr ⟨Int.natCast_dvd_natCast.mpr h4,
        (zmod_eq_iff_modEq _ _).mp (by simpa using h3)⟩⟩
      · rw [Int.ceil_le]; push_cast; rw [le_div_iff₀ hA0] at h1; linarith
      · rw [Int.le_floor]; push_cast; rw [div_le_iff₀ hA0] at h2; linarith
    · intro z hz
      simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_Icc] at hz ⊢
      obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
      have hzR1 : a₁ * A ≤ (z : ℝ) := Int.ceil_le.mp hz1
      have hzR2 : (z : ℝ) ≤ b₁ * A := Int.le_floor.mp hz2
      have hzpos : (1 : ℝ) ≤ z := by nlinarith
      have hz0 : 0 ≤ z := by exact_mod_cast (by linarith : (0 : ℝ) ≤ z)
      have ht : ((z.toNat : ℕ) : ℤ) = z := Int.toNat_of_nonneg hz0
      have htR : ((z.toNat : ℕ) : ℝ) = z := by exact_mod_cast ht
      obtain ⟨hd, hm⟩ := (key z).mp hz3
      rw [← ht] at hd hm
      refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
      · have : (1 : ℤ) ≤ z := by exact_mod_cast hzpos
        omega
      · apply Nat.le_floor; rw [htR]; nlinarith
      · rw [htR, le_div_iff₀ hA0]; linarith
      · rw [htR, div_le_iff₀ hA0]; linarith
      · have := (zmod_eq_iff_modEq ((z.toNat : ℕ) : ℤ) u₀).mpr hm
        rwa [Int.cast_natCast] at this
      · exact_mod_cast hd
    · intro u _; simp
    · intro z hz
      simp only [coe_filter, Set.mem_setOf_eq, mem_Icc] at hz
      have hzR1 : a₁ * A ≤ (z : ℝ) := Int.ceil_le.mp hz.1.1
      have hz0 : 0 ≤ z := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ z)
      exact Int.toNat_of_nonneg hz0
  rw [hcard, card_filtro_PA (Nat.mul_pos hℓ hS1)]
  have hab' : (a₁ * A - r) / ((ℓ * S : ℕ) : ℝ) ≤ (b₁ * A - r) / ((ℓ * S : ℕ) : ℝ) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have := Int.abs_card_Icc_ceil_floor_sub_le hab'
  have he : (b₁ * A - r) / ((ℓ * S : ℕ) : ℝ) - (a₁ * A - r) / ((ℓ * S : ℕ) : ℝ) =
      (b₁ - a₁) * A / (ℓ * S) := by push_cast; ring
  rw [he] at this
  exact this

/-- **A soma de ρ_S(u) sobre `u ≡ u₀ (mod S)`, `u/A ∈ [a₁, b₁]`**. -/
theorem soma_rho {S : ℕ} [NeZero S] (u₀ : ZMod S) {A a₁ b₁ : ℝ} (hA : 1 ≤ A)
    (ha₁ : 1 ≤ a₁) (hab : a₁ ≤ b₁) (hb₁ : b₁ ≤ 16) :
    |∑ u ∈ (Icc 1 ⌊16 * A⌋₊).filter (fun u : ℕ => (a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁) ∧
        (u : ZMod S) = u₀), rhoS S u - (b₁ - a₁) * A * kappaS S / S| ≤ 3 + Real.log (16 * A) := by
  have hS1 : 1 ≤ S := Nat.pos_of_ne_zero (NeZero.ne S)
  have hSR : (1 : ℝ) ≤ S := by exact_mod_cast hS1
  have hA0 : 0 < A := by linarith
  set L := ⌊16 * A⌋₊ with hL
  set U := (Icc 1 L).filter (fun u : ℕ => (a₁ ≤ (u : ℝ) / A ∧ (u : ℝ) / A ≤ b₁) ∧
    (u : ZMod S) = u₀) with hU
  have hLA : (L : ℝ) ≤ 16 * A := Nat.floor_le (by linarith)
  have hL15 : 15 * A ≤ (L : ℝ) := by
    have := Nat.lt_floor_add_one (16 * A)
    rw [← hL] at this; linarith
  have hL1 : 1 ≤ L := by
    have : (1 : ℝ) ≤ L := by linarith
    exact_mod_cast this
  have hLpos : (0 : ℝ) < L := by linarith
  -- troca das somas
  have hswap : ∑ u ∈ U, rhoS S u = ∑ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
      (ArithmeticFunction.moebius ℓ : ℝ) / ℓ * ((U.filter (fun u => ℓ ∣ u)).card : ℝ) := by
    unfold rhoS
    rw [sum_comm' (t' := (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S))
      (s' := fun ℓ => U.filter (fun u => ℓ ∣ u))]
    · refine sum_congr rfl fun ℓ _ => ?_
      rw [sum_const, nsmul_eq_mul]; ring
    · intro u ℓ
      simp only [mem_filter, Nat.mem_divisors, mem_Icc]
      constructor
      · rintro ⟨hu, ⟨hdvd, hu0⟩, hcop⟩
        have huL : u ≤ L := (mem_Icc.mp (mem_filter.mp hu).1).2
        exact ⟨⟨hu, hdvd⟩, ⟨Nat.pos_of_dvd_of_pos hdvd (by omega),
          (Nat.le_of_dvd (by omega) hdvd).trans huL⟩, hcop⟩
      · rintro ⟨⟨hu, hdvd⟩, _, hcop⟩
        have hu1 : 1 ≤ u := (mem_Icc.mp (mem_filter.mp hu).1).1
        exact ⟨hu, ⟨hdvd, by omega⟩, hcop⟩
  have hN : ∀ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
      |((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S)| ≤ 1 := by
    intro ℓ hℓ
    rw [mem_filter, mem_Icc] at hℓ
    exact conta_N hℓ.1.1 hℓ.2 u₀ hA ha₁ hab hb₁
  have hK : ∑ ℓ ∈ Icc 1 L, termoK S ℓ = ∑ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
      (ArithmeticFunction.moebius ℓ : ℝ) / (ℓ : ℝ) ^ 2 := by
    rw [sum_filter]; rfl
  have hdecomp : ∑ u ∈ U, rhoS S u - (b₁ - a₁) * A * kappaS S / S =
      (∑ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
        (ArithmeticFunction.moebius ℓ : ℝ) / ℓ *
          (((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S))) +
      (b₁ - a₁) * A / S * (∑ ℓ ∈ Icc 1 L, termoK S ℓ - kappaS S) := by
    have e : ∀ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
        (ArithmeticFunction.moebius ℓ : ℝ) / ℓ *
          (((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S)) =
        (ArithmeticFunction.moebius ℓ : ℝ) / ℓ * ((U.filter (fun u => ℓ ∣ u)).card : ℝ) -
          (b₁ - a₁) * A / S * ((ArithmeticFunction.moebius ℓ : ℝ) / (ℓ : ℝ) ^ 2) := by
      intro ℓ hℓ
      have hℓ0 : (ℓ : ℝ) ≠ 0 := by
        rw [mem_filter, mem_Icc] at hℓ; exact_mod_cast (by omega : ℓ ≠ 0)
      field_simp; try ring
    rw [sum_congr rfl e, sum_sub_distrib, ← mul_sum, hswap, hK]
    ring
  rw [hdecomp]
  have hT1 : |∑ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
      (ArithmeticFunction.moebius ℓ : ℝ) / ℓ *
        (((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S))| ≤
      Real.log (16 * A) + 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have hle : ∀ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
        |(ArithmeticFunction.moebius ℓ : ℝ) / ℓ *
          (((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S))| ≤ (ℓ : ℝ)⁻¹ := by
      intro ℓ hℓ
      rw [abs_mul, abs_div]
      have hm : |(ArithmeticFunction.moebius ℓ : ℝ)| ≤ 1 := by
        have := ArithmeticFunction.abs_moebius_le_one (n := ℓ); exact_mod_cast this
      have hℓpos : (0 : ℝ) < ℓ := by
        rw [mem_filter, mem_Icc] at hℓ; exact_mod_cast (by omega : 0 < ℓ)
      rw [abs_of_pos hℓpos]
      calc |(ArithmeticFunction.moebius ℓ : ℝ)| / ℓ *
            |((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S)|
          ≤ 1 / ℓ * 1 := by
            gcongr
            exact hN ℓ hℓ
        _ = (ℓ : ℝ)⁻¹ := by ring
    refine (sum_le_sum hle).trans ?_
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun ℓ _ _ => by positivity)).trans ?_
    have hh := Nat.sum_Icc_inv_le_log_add_one hL1
    have hlog : Real.log L ≤ Real.log (16 * A) := Real.log_le_log hLpos hLA
    linarith
  have hT2 : |(b₁ - a₁) * A / S * (∑ ℓ ∈ Icc 1 L, termoK S ℓ - kappaS S)| ≤ 1 := by
    rw [abs_mul, abs_sub_comm]
    have hc := cauda_kappa S hL1
    have hpos : 0 ≤ (b₁ - a₁) * A / S := by
      apply div_nonneg _ (by positivity); nlinarith
    rw [abs_of_nonneg hpos]
    calc (b₁ - a₁) * A / S * |kappaS S - ∑ ℓ ∈ Icc 1 L, termoK S ℓ|
        ≤ (15 * A) * (1 / L) := by
          apply mul_le_mul _ hc (abs_nonneg _) (by positivity)
          rw [div_le_iff₀ (by positivity)]
          nlinarith
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one hLpos]; exact hL15
  calc |(∑ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
        (ArithmeticFunction.moebius ℓ : ℝ) / ℓ *
          (((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S))) +
        (b₁ - a₁) * A / S * (∑ ℓ ∈ Icc 1 L, termoK S ℓ - kappaS S)|
      ≤ |∑ ℓ ∈ (Icc 1 L).filter (fun ℓ => Nat.Coprime ℓ S),
          (ArithmeticFunction.moebius ℓ : ℝ) / ℓ *
            (((U.filter (fun u => ℓ ∣ u)).card : ℝ) - (b₁ - a₁) * A / (ℓ * S))| +
        |(b₁ - a₁) * A / S * (∑ ℓ ∈ Icc 1 L, termoK S ℓ - kappaS S)| := abs_add_le _ _
    _ ≤ 3 + Real.log (16 * A) := by linarith

end H1Lichtman

#print axioms H1Lichtman.kappa_prod
#print axioms H1Lichtman.card_SL_kappa
#print axioms H1Lichtman.nUnid_eq
#print axioms H1Lichtman.cauda_kappa
#print axioms H1Lichtman.soma_rho
