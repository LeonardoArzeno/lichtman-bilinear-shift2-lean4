/-
# A parte crua refinada: cada lado com ganho contra um lado O(1)   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Correção da cota da parte crua das arestas ligadas
  (H13NormaAssinada): ali a linha com ganho era multiplicada pela coluna crua, que tem o fator (1+B)^k
  do tamanho da memória; com B ≥ 2Rk isso impede a assintótica. Como em Lichtman (11.13), a parte com
  I = ∅ tem linha O(1) e a parte com S = ∅ tem coluna O(1), sem B.

DEFINIÇÕES
  transKI0 = transK nas transições sem primo que volta;  transKS0 = transK nas escolhas que não guardam;
  kBrutoSany = kBruto nas escolhas que guardam algum primo;  kBrutoS0 = kBruto nas que não guardam.
  rhoBruto2 = o quadrado da norma de `norma_bruto2`.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_nasc_le` : Σ_a ∏_i fcB(a_i)/V_i·[a_i não guardado] ≤ 1.
  * `linha_transKI0` : linha das transições sem primo que volta ≤ 2^k·16·H_K (sem B).
  * `coluna_transKS0` : coluna das escolhas que não guardam ≤ 16·H_K·∏(1 + 1/V_i) (sem B).
  * `soma_escolhasS` : a soma nas escolhas do núcleo da coluna (o ganho das posições pelo teste 2).
  * `coluna_brutoSany` : coluna com ganho das escolhas que guardam, com qualquer I:
        ≤ ∏(1 + 1/V_i)·2^k·16·(2B/(nA+1)^k + (1+B)^k e^{−Λ/4}).
  * `norma_bruto2` : ‖E^{ligada, crua}‖² ≤ rhoBruto2 B Λ = O_k(1)·(2B/(nA+1)^k + (1+B)^k e^{−Λ/4}).
  * `hK_explicita2` : ‖E‖² ≤ 3(rhoLimpa + rhoBruto2 + rhoMaior) (a hipótese hK com a crua refinada).

HIPÓTESES (não provadas aqui)
  * as de `hK_explicita`: `Hip`, `HipSup`, V_i > 0, D > 0, DYM ≥ 1, Y ≥ 1, N ≥ 1, Ξ > 0,
    1/(N+1) + Ξ/Y ≤ raio, Pmin > 0 abaixo dos primos, 1 ≤ Λ ≤ λ_i.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1), (6.1), (9.16), (11.11)–(11.15).
-/
import H13NormaAssinada
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

section defs
variable (O : DadosOp)

open Classical in
/-- `transK` só nas transições sem primo que volta (`I = ∅`). -/
noncomputable def transKI0 (K : ℤ → ℤ → ℤ → ℂ) (Dd : ℝ) (σ : O.EstM) (c : O.Escolha)
    (σ' : O.EstM) : ℂ :=
  if ∃ i : O.J, ∃ ℓ, (σ'.2.1 i (c.1 i), ℓ) ∈ σ.2.2 then 0 else O.transK K Dd σ c σ'

open Classical in
/-- `transK` só nas escolhas que não guardam primo (`S = ∅`). -/
noncomputable def transKS0 (K : ℤ → ℤ → ℤ → ℂ) (Dd : ℝ) (σ : O.EstM) (c : O.Escolha)
    (σ' : O.EstM) : ℂ :=
  if c.2 = ∅ then O.transK K Dd σ c σ' else 0

end defs

open Classical in
theorem soma_nasc_le (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) (P : Finset (ℕ × ℕ)) :
    ∑ a ∈ Afam O.α O.x O.J, ∏ i : O.J,
      (fcB P (a i) / O.Vi i * (if ∃ ℓ, (a i, ℓ) ∈ P then (0 : ℝ) else 1)) ≤ 1 := by
  have e : ∑ a ∈ Afam O.α O.x O.J, ∏ i : O.J,
      (fcB P (a i) / O.Vi i * (if ∃ ℓ, (a i, ℓ) ∈ P then (0 : ℝ) else 1)) =
      ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
        (fcB P p / O.Vi i * (if ∃ ℓ, (p, ℓ) ∈ P then (0 : ℝ) else 1)) := by
    unfold Afam
    rw [Finset.prod_univ_sum]
  rw [e]
  calc ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
        (fcB P p / O.Vi i * (if ∃ ℓ, (p, ℓ) ∈ P then (0 : ℝ) else 1))
      ≤ ∏ _i : O.J, (1 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro i _
          apply Finset.sum_nonneg
          intro p _
          have := hV i i.2
          exact mul_nonneg (div_nonneg (fcB_nonneg _ _) this.le) (by split_ifs <;> norm_num)
        · intro i _
          have hVi := hV i i.2
          calc ∑ p ∈ Pint O.α O.x i,
                (fcB P p / O.Vi i * (if ∃ ℓ, (p, ℓ) ∈ P then (0 : ℝ) else 1))
              ≤ ∑ p ∈ Pint O.α O.x i, O.wP i p := by
                refine Finset.sum_le_sum (fun p hp => ?_)
                have hp0 : (0 : ℝ) < p := by exact_mod_cast (prime_of_mem_Pint hp).pos
                unfold fcB wP
                by_cases hpend : ∃ ℓ, (p, ℓ) ∈ P
                · rw [if_pos hpend, if_pos hpend, mul_zero]; positivity
                · rw [if_neg hpend, if_neg hpend, mul_one, div_div]
                  apply one_div_le_one_div_of_le (by positivity)
                  nlinarith
            _ = 1 := soma_wP hVi
    _ = 1 := Finset.prod_const_one

open Classical in
/-- **A linha das transições sem primo que volta** (Lichtman, (11.13): "para I = ∅ é O_k(1)"):
sem a memória a soma dos nascimentos é ≤ 1. -/
theorem linha_transKI0 {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (K : ℤ → ℤ → ℤ → ℂ) (hKs : ∀ t a b, K t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y) {Hk : ℝ}
    (hKsum : ∀ a b, ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖K k a b‖ ≤ Hk)
    (s : O.SM Dd B) :
    ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transKI0 K Dd s.1 c s'.1‖ ≤ 2 ^ O.J.card * (16 * Hk) := by
  have hHk : 0 ≤ Hk := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hKsum 0 0)
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have hvcop := (mem_SM s).2.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s.1.1.1 := by
    have := SM_caixa s
    unfold caixaV at this
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
  have hnasc := soma_nasc_le HS hV s.1.2.2
  have hcada : ∀ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.transKI0 K Dd s.1 c s'.1‖ ≤
      1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) := by
    intro c
    have hd0 : 0 < prodTup (dPos s.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
    refine (soma_alvos_abst s c (fun s' => ‖O.transKI0 K Dd s.1 c s'.1‖) (fun _ => norm_nonneg _) ?_
      (fun y => 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, (fcB s.1.2.2 (y.2 i) / O.Vi i *
          (if ∃ ℓ, (y.2 i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1))) *
        (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 y.1 then
          ‖K (detN s.1.1 y.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd y.2)
            (aProd (bPos s.1.2.1 c.1))‖ else 0)) ?_ ?_).trans ?_
    · intro s' h
      have hne : O.transKI0 K Dd s.1 c s'.1 ≠ 0 := fun h0 => h (by rw [h0, norm_zero])
      unfold transKI0 at hne
      split_ifs at hne with hp
      · exact absurd rfl hne
      · unfold transK at hne
        split_ifs at hne with hcT
        · exact ⟨hcT.1, hcT.2.2.2.2.1⟩
        · exact absurd rfl hne
    · intro y
      apply mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun (i : O.J) _ => mul_nonneg
          (div_nonneg (fcB_nonneg _ _) (hV i i.2).le) (by split_ifs <;> norm_num))))
      split_ifs <;> simp
    · intro s'
      have hG0 : 0 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
          (∏ i : O.J, (fcB s.1.2.2 (bPos s'.1.2.1 c.1 i) / O.Vi i *
            (if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1))) *
          (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 s'.1.1 then
            ‖K (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd (bPos s'.1.2.1 c.1))
              (aProd (bPos s.1.2.1 c.1))‖ else 0) := by
        apply mul_nonneg (mul_nonneg (by positivity)
          (Finset.prod_nonneg (fun (i : O.J) _ => mul_nonneg
            (div_nonneg (fcB_nonneg _ _) (hV i i.2).le) (by split_ifs <;> norm_num))))
        split_ifs <;> simp
      unfold transKI0
      by_cases hp : ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
      · rw [if_pos hp, norm_zero]; exact hG0
      · rw [if_neg hp]
        have hone : ∀ i : O.J, (if ∃ ℓ, (bPos s'.1.2.1 c.1 i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1) = 1 :=
          fun i => if_neg (fun h => hp ⟨i, h⟩)
        simp only [hone, mul_one]
        unfold transK
        split_ifs with hcT h2
        · obtain ⟨_, hD1, _, _, _, _, _⟩ := hcT
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (abs_pesoR_le H hV hD s.1 c s'.1 hD1) (norm_nonneg _)
        · exact absurd hcT.2.2.2.1 h2
        · rw [norm_zero]
          apply mul_nonneg (mul_nonneg (by positivity)
            (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
          first | exact norm_nonneg _ | exact le_refl 0 | simp
        · rw [norm_zero]
          apply mul_nonneg (mul_nonneg (by positivity)
            (Finset.prod_nonneg (fun (i : O.J) _ => div_nonneg (fcB_nonneg _ _) (hV i i.2).le)))
          first | exact norm_nonneg _ | exact le_refl 0 | simp
    · rw [Finset.sum_product, Finset.sum_comm]
      have hcx := caixaV_limites hDYM
      calc ∑ a ∈ Afam O.α O.x O.J, ∑ v' ∈ O.caixaV Dd,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, (fcB s.1.2.2 (a i) / O.Vi i *
              (if ∃ ℓ, (a i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1))) *
            (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 v' then
              ‖K (detN s.1.1 v' / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd a)
                (aProd (bPos s.1.2.1 c.1))‖ else 0)
          = ∑ a ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, (fcB s.1.2.2 (a i) / O.Vi i *
              (if ∃ ℓ, (a i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1))) *
            ∑ v' ∈ O.caixaV Dd,
            (if (prodTup (dPos s.1.2.1 c.1) : ℤ) ∣ detN s.1.1 v' then
              ‖K (detN s.1.1 v' / (prodTup (dPos s.1.2.1 c.1) : ℤ)) (aProd a)
                (aProd (bPos s.1.2.1 c.1))‖ else 0) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            exact (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ a ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i : O.J, (fcB s.1.2.2 (a i) / O.Vi i *
              (if ∃ ℓ, (a i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1))) * (16 * Hk) := by
            refine Finset.sum_le_sum (fun a _ => ?_)
            apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity)
              (Finset.prod_nonneg (fun (i : O.J) _ => mul_nonneg
                (div_nonneg (fcB_nonneg _ _) (hV i i.2).le) (by split_ifs <;> norm_num))))
            refine (soma_alvos_K (Y := O.Y) hvcop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊ hcx
              (prodTup (dPos s.1.2.1 c.1)) hd0
              (fun k => ‖K k (aProd a) (aProd (bPos s.1.2.1 c.1))‖) (fun _ => norm_nonneg _)
              (fun k hk => hKs k _ _ (fun h0 => hk (by rw [h0, norm_zero])))).trans ?_
            exact mul_le_mul_of_nonneg_left (hKsum _ _) (by norm_num)
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) *
            ∑ a ∈ Afam O.α O.x O.J, ∏ i : O.J, (fcB s.1.2.2 (a i) / O.Vi i *
              (if ∃ ℓ, (a i, ℓ) ∈ s.1.2.2 then (0 : ℝ) else 1)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun a _ => ?_)
            ring
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) * 1 :=
            mul_le_mul_of_nonneg_left hnasc (by positivity)
        _ = _ := mul_one _
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s' : O.SM Dd B, ‖O.transKI0 K Dd s.1 c s'.1‖
      ≤ ∑ _c : O.Escolha, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = 2 ^ O.J.card * (16 * Hk) := by
        rw [Finset.sum_const, Finset.card_univ, card_Escolha, nsmul_eq_mul]
        push_cast
        field_simp

open Classical in
/-- **A coluna das escolhas que não guardam primo** (Lichtman, adjunta de (11.13): "S = ∅ dá O_k(1)"):
os primos que saem morrem e a soma dos seus pesos ν é ≤ 1. -/
theorem coluna_transKS0 {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    (K : ℤ → ℤ → ℤ → ℂ) (hKs : ∀ t a b, K t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y) {Hk : ℝ}
    (hKsum : ∀ a b, ∑ k ∈ Finset.Icc (-⌈9 * O.Y⌉) ⌈9 * O.Y⌉, ‖K (-k) a b‖ ≤ Hk)
    (s' : O.SM Dd B) :
    ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.transKS0 K Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1 ≤
      16 * Hk * ∏ i : O.J, (1 + 1 / O.Vi i) := by
  have hHk : 0 ≤ Hk := le_trans (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hKsum 0 0)
  set Cb : ℝ := ∏ i : O.J, (1 + 1 / O.Vi i) with hCb
  have hCb0 : 0 ≤ Cb := Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hm' := medM_pos HS hV s'
  have hv'cop : Nat.Coprime s'.1.1.1 s'.1.1.2 := (mem_SM s').2.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hXv : ⌈Dd * O.Y * O.M⌉₊ ≤ s'.1.1.1 := by
    have := SM_caixa s'
    unfold caixaV at this
    exact (Finset.mem_Icc.mp (Finset.mem_product.mp this).1).1
  have hcada : ∀ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.transKS0 K Dd s.1 c s'.1‖ * O.medM s.1 /
      O.medM s'.1 ≤ if c.2 = ∅ then 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) else 0 := by
    intro c
    by_cases hc2 : c.2 = ∅
    swap
    · rw [if_neg hc2]
      apply le_of_eq
      refine Finset.sum_eq_zero (fun s _ => ?_)
      unfold transKS0
      rw [if_neg hc2, norm_zero, zero_mul, zero_div]
    rw [if_pos hc2]
    set v' := s'.1.1 with hv'
    set P' := s'.1.2.2 with hP'
    set a := bPos s'.1.2.1 c.1 with ha
    set d := prodTup (dPos s'.1.2.1 c.1) with hd
    have hd0 : 0 < d := prodTup_pos (dPos_mem_Tup (mem_SM s').1 c.1)
    set Φ : (ℕ × ℕ) × (O.J → ℕ) × Finset O.J → ℝ := fun y =>
      (1 / ((O.nA + 1 : ℝ) ^ O.J.card)) * (∏ i ∈ y.2.2, 1 / O.Vi i) *
      (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (y.2.1 i, ℓ) ∈ P' then (1 : ℝ) else 0)
        else O.nuP (y.2.1 i))) *
      (if (d : ℤ) ∣ detN y.1 v' then
        ‖K (detN y.1 v' / (d : ℤ)) (aProd a) (aProd y.2.1)‖ else 0) with hΦ
    have hΦ0 : ∀ y, 0 ≤ Φ y := by
      intro y
      rw [hΦ]; dsimp only
      apply mul_nonneg (mul_nonneg (mul_nonneg (by positivity) _) _)
      · split_ifs <;> simp
      · exact Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
      · exact Finset.prod_nonneg (fun i _ => by
          split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
    refine (soma_fontes_abst s' c
      (fun s => ‖O.transKS0 K Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1) ?_ ?_ Φ hΦ0 ?_).trans ?_
    · intro s; have := medM_pos HS hV s; positivity
    · intro s h
      have hne : O.transK K Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply h
        unfold transKS0; rw [if_pos hc2, h0, norm_zero, zero_mul, zero_div]
      unfold transK at hne
      split_ifs at hne with hcT
      · have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by intro h0; apply hne; rw [h0]; simp
        exact ⟨hcT.1, hcT.2.2.2.2.1, lin_de_pesoR s.1 c s'.1 hpR⟩
      · exact absurd rfl hne
    · intro s
      unfold transKS0
      rw [if_pos hc2]
      unfold transK
      split_ifs with hcT
      · have hdt : dPos s'.1.2.1 c.1 = dPos s.1.2.1 c.1 := hcT.1.1
        have hdv : (d : ℤ) ∣ detN s.1.1 v' := by
          have := hcT.2.2.2.1
          rw [hd, hdt]; exact this
        have hcp := coluna_pesoR H HS hV hD s s' c hcT
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        have e : |O.pesoR Dd s.1 c s'.1| * ‖K (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
            (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ * O.medM s.1 / O.medM s'.1 =
            (|O.pesoR Dd s.1 c s'.1| * O.medM s.1 / O.medM s'.1) *
            ‖K (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
              (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ := by ring
        rw [e]
        simp only [hΦ]
        rw [if_pos hdv, show (prodTup (dPos s.1.2.1 c.1) : ℤ) = (d : ℤ) by rw [hd, hdt]]
        exact mul_le_mul_of_nonneg_right hcp (norm_nonneg _)
      · rw [norm_zero, zero_mul, zero_div]; exact hΦ0 _
    · have hfonte : ∀ bb : O.J → ℕ, ∑ v ∈ O.caixaV Dd,
          (if (d : ℤ) ∣ detN v v' then
            ‖K (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0) ≤ 16 * Hk := by
        intro bb
        refine (soma_fontes_K (Y := O.Y) hv'cop hX1 hXv (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊
          (caixaV_limites hDYM) d hd0 (fun k => ‖K k (aProd a) (aProd bb)‖)
          (fun _ => norm_nonneg _) (fun k hk => hKs k _ _ (fun h0 => hk (by rw [h0, norm_zero])))).trans ?_
        exact mul_le_mul_of_nonneg_left (hKsum _ _) (by norm_num)
      have hsomab : ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
            (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i)) ≤ 1 := by
        have e : ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
            (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))
            = ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
              (if i ∈ c.2 then (if ∃ ℓ, (p, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP p) := by
          unfold Afam
          rw [Finset.prod_univ_sum]
        rw [e]
        calc ∏ i : O.J, ∑ p ∈ Pint O.α O.x i,
              (if i ∈ c.2 then (if ∃ ℓ, (p, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP p)
            ≤ ∏ _i : O.J, (1 : ℝ) := by
              apply Finset.prod_le_prod₀
              · intro i _
                apply Finset.sum_nonneg
                intro p _
                split_ifs <;> first | exact nuP_nonneg hV _ | norm_num
              · intro i _
                have hi : i ∉ c.2 := by rw [hc2]; exact Finset.notMem_empty i
                simp only [hi, ↓reduceIte]
                have h1 : ∑ p ∈ Pint O.α O.x i, O.nuP p ≤ ∑ p ∈ Pint O.α O.x i, O.wP i p :=
                  Finset.sum_le_sum (fun p hp => nuP_le_wP HS hV i.2 hp)
                rw [soma_wP (hV i i.2)] at h1
                exact h1
          _ = 1 := Finset.prod_const_one
      have hsomaI : ∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i = ∏ i : O.J, (1 + 1 / O.Vi i) := by
        rw [Finset.prod_one_add, Finset.powerset_univ]
      calc ∑ y ∈ O.caixaV Dd ×ˢ (Afam O.α O.x O.J ×ˢ (Finset.univ : Finset (Finset O.J))), Φ y
          = ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J, ∑ v ∈ O.caixaV Dd, Φ (v, bb, I) := by
            rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product, Finset.sum_comm]
        _ ≤ ∑ I : Finset O.J, ∑ bb ∈ Afam O.α O.x O.J,
              1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
              (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                else O.nuP (bb i))) * (16 * Hk) := by
            refine Finset.sum_le_sum (fun I _ => Finset.sum_le_sum (fun bb _ => ?_))
            have hA0 : (0 : ℝ) ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                  else O.nuP (bb i))) := by
              apply mul_nonneg (mul_nonneg (by positivity) (Finset.prod_nonneg (fun i _ => by
                have := hV i i.2; positivity)))
              exact Finset.prod_nonneg (fun i _ => by
                split_ifs <;> first | exact nuP_nonneg hV _ | norm_num)
            have e := Finset.mul_sum (O.caixaV Dd) (fun v => if (d : ℤ) ∣ detN v v' then
                ‖K (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0)
              (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                  else O.nuP (bb i))))
            calc ∑ v ∈ O.caixaV Dd, Φ (v, bb, I)
                = ∑ v ∈ O.caixaV Dd, (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) *
                    (∏ i : O.J, (if i ∈ c.2 then (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0)
                      else O.nuP (bb i)))) * (if (d : ℤ) ∣ detN v v' then
                    ‖K (detN v v' / (d : ℤ)) (aProd a) (aProd bb)‖ else 0) := rfl
              _ = _ := e.symm
              _ ≤ _ := mul_le_mul_of_nonneg_left (hfonte bb) hA0
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) *
              ((∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i) *
                ∑ bb ∈ Afam O.α O.x O.J, ∏ i : O.J, (if i ∈ c.2 then
                  (if ∃ ℓ, (bb i, ℓ) ∈ P' then (1 : ℝ) else 0) else O.nuP (bb i))) := by
            rw [Finset.sum_mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun bb _ => ?_)
            ring
        _ ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk) * (Cb * 1) := by
            rw [hsomaI]
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            exact mul_le_mul_of_nonneg_left hsomab hCb0
        _ = 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) := by ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.transKS0 K Dd s.1 c s'.1‖ * O.medM s.1 /
        O.medM s'.1
      ≤ ∑ c : O.Escolha, (if c.2 = ∅ then 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb)
          else 0) := Finset.sum_le_sum (fun c _ => hcada c)
    _ = ∑ l : O.J → Fin (O.nA + 1), ∑ S : Finset O.J,
          (if S = ∅ then 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) else 0) :=
        Fintype.sum_prod_type _
    _ = ∑ _l : O.J → Fin (O.nA + 1), 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (16 * Hk * Cb) := by
        refine Finset.sum_congr rfl (fun l _ => ?_)
        rw [Finset.sum_ite_eq']
        simp
    _ = 16 * Hk * Cb := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, nsmul_eq_mul]
        push_cast
        field_simp

/-! ## A coluna com ganho para as escolhas que guardam algum primo (qualquer I) -/

open Classical in
/-- **A soma nas escolhas do núcleo da coluna** (a parte de `coluna_brutoS` que não depende do
núcleo): o ganho das posições pelo teste 2 do alvo. -/
theorem soma_escolhasS (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B : ℕ}
    (hDYM : 0 < Dd * O.Y * O.M) {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i)
    (s' : O.SM Dd B) (hgood : O.bomL (s'.1.1, s'.1.2.1)) :
    ∑ c : O.Escolha, ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
        O.wS s'.1.2.2 c.2 b * 16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) ≤
      2 ^ O.J.card * 16 *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) := by
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have ht' : s'.1.2.1 ∈ O.Tup (O.nA + 1) := (mem_SM s').1
  have hv'cop : Nat.Coprime s'.1.1.1 s'.1.1.2 := (mem_SM s').2.2
  have hcons' := consist_SM s'
  have hPB : s'.1.2.2.card ≤ B := by
    have := (mem_SM s').2.1
    unfold memorias at this
    exact (Finset.mem_filter.mp this).2
  set Q' := s'.1.2.2.image Prod.fst with hQ'
  have hQB : Q'.card ≤ B := Finset.card_image_le.trans hPB
  have hQ'mem : ∀ p, p ∈ Q' ↔ ∃ ℓ, (p, ℓ) ∈ s'.1.2.2 := by
    intro p
    rw [hQ', Finset.mem_image]
    constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, hq⟩
    · rintro ⟨ℓ, hℓ⟩; exact ⟨(p, ℓ), hℓ, rfl⟩
  have h2' : O.teste2 s'.1.2.1 (rV s'.1.1) := hgood.2
  have hv'box : s'.1.1 ∈ O.caixaV Dd := SM_caixa s'
  have hstep2 : ∑ c : O.Escolha, ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
        O.wS s'.1.2.2 c.2 b * 16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) =
      16 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J,
        ∑ l : O.J → Fin (O.nA + 1), O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) := by
    calc ∑ c : O.Escolha, ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
            O.wS s'.1.2.2 c.2 b * 16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0)
        = ∑ l : O.J → Fin (O.nA + 1), ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 S b * 16 *
            (if O.admBS Dd s'.1 S l b then 1 else 0) := Fintype.sum_prod_type _
      _ = ∑ S : Finset O.J, ∑ l : O.J → Fin (O.nA + 1), ∑ b ∈ Afam O.α O.x O.J,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 S b * 16 *
            (if O.admBS Dd s'.1 S l b then 1 else 0) := Finset.sum_comm
      _ = ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            16 / ((O.nA + 1 : ℝ) ^ O.J.card) *
              (O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0)) := by
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun l _ => ?_))
          ring
      _ = _ := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun S _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => ?_)
          rw [Finset.mul_sum]
  set K0 : ℝ := 2 * B + (1 + (B : ℝ)) ^ O.J.card * (O.nA + 1 : ℝ) ^ O.J.card * Real.exp (-Λ / 4)
    with hK0
  have hK00 : 0 ≤ K0 := by positivity
  have hstep3 : ∀ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
      O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) ≤ K0 := by
    intro S
    rcases S.eq_empty_or_nonempty with h0 | hSne
    · have hz : ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
          O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero (fun b _ => Finset.sum_eq_zero (fun l _ => ?_))
        rw [if_neg, mul_zero]
        rintro ⟨v, _, hc⟩
        have := hc.1
        rw [h0] at this
        exact Finset.not_nonempty_empty this
      rw [hz]; exact hK00
    · obtain ⟨I', hI'⟩ : ∃ I' : Finset ℕ, I' = S.map (Function.Embedding.subtype (· ∈ O.J)) :=
        ⟨_, rfl⟩
      have hIJ : I' ⊆ O.J := by
        intro j hj
        rw [hI'] at hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact i.2
      have hIne : I'.Nonempty := by rw [hI']; exact hSne.map
      have hmemI : ∀ i : O.J, i.1 ∈ I' ↔ i ∈ S := by
        intro i
        rw [hI', Finset.mem_map]
        constructor
        · rintro ⟨j, hj, hji⟩
          have : j = i := Subtype.ext hji
          rw [← this]; exact hj
        · intro hi; exact ⟨i, hi, rfl⟩
      have hadmS : ∀ l b, b ∈ Afam O.α O.x O.J → O.admBS Dd s'.1 S l b →
          (∀ i ∈ I', aExt b i ∈ Q') →
          Nat.Coprime (aProd b) (prodTup s'.1.2.1) ∧
          ∃ m : ℤ, (fun p => theta0 s'.1.1 p (retaMem s'.1.2.2 p) (prodTup s'.1.2.1 : ℤ))
                (aExt b (I'.sup id)) - 16 / (aExt b (I'.sup id) : ℝ) ≤
              2 * ((prodTup (dPos s'.1.2.1 l) * O.Zv I' b * O.Tv I' b : ℕ) : ℝ) * rV s'.1.1 - m ∧
            2 * ((prodTup (dPos s'.1.2.1 l) * O.Zv I' b * O.Tv I' b : ℕ) : ℝ) * rV s'.1.1 - m ≤
              (fun p => theta0 s'.1.1 p (retaMem s'.1.2.2 p) (prodTup s'.1.2.1 : ℤ))
                (aExt b (I'.sup id)) := by
        intro l b hb hadm _
        obtain ⟨v, hv, -, hcopv, hdet, hlines, hne⟩ := hadm
        refine ⟨cop_aProd_prodTup HS hb ht' hne, ?_⟩
        have hist := sup_mem_of_nonempty hIne
        have histJ := hIJ hist
        have hiS : (⟨I'.sup id, histJ⟩ : O.J) ∈ S := (hmemI ⟨I'.sup id, histJ⟩).mp hist
        have hq := hlines _ hiS
        rw [← aExt_val b ⟨I'.sup id, histJ⟩] at hq
        have hex : ∃ ℓ, (aExt b (I'.sup id), ℓ) ∈ s'.1.2.2 := ⟨_, hq⟩
        have hr := retaMem_mem hex
        have hl : linP (aExt b (I'.sup id)) v = retaMem s'.1.2.2 (aExt b (I'.sup id)) := by
          have := hcons'.2 _ hq _ hr rfl
          exact congrArg Prod.snd this
        obtain ⟨hb1, hb2, hx1⟩ := razao_caixa hDYM hv'box hv
        exact fase_de_adm HS hΛ hlam hx1 hv'cop hcopv hb1 hb2 ht' l hb hne hIJ hIne hdet hl
      have hnc := nucleo_cru HS hV ht' h2' Q' hIJ hIne
        (fun p => theta0 s'.1.1 p (retaMem s'.1.2.2 p) (prodTup s'.1.2.1 : ℤ))
        (O.admBS Dd s'.1 S) hadmS
      have hle : ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
          O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0) ≤
          ∑ b ∈ Afam O.α O.x O.J, ∑ l : O.J → Fin (O.nA + 1),
            (if O.admBS Dd s'.1 S l b ∧ ∀ i ∈ I', aExt b i ∈ Q' then
              O.pesoTf I' (O.tfv I' b) else 0) := by
        refine Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun l _ => ?_))
        have hps := peso_S HS hV s'.1.2.2 S hIJ hmemI hQ'mem hb
        by_cases hadm : O.admBS Dd s'.1 S l b
        · rw [if_pos hadm, mul_one]
          by_cases hQ : ∀ i ∈ I', aExt b i ∈ Q'
          · rw [if_pos ⟨hadm, hQ⟩]
            rw [if_pos hQ] at hps
            exact hps
          · rw [if_neg (fun h => hQ h.2)]
            rw [if_neg hQ] at hps
            exact hps
        · rw [if_neg hadm, mul_zero]
          split_ifs
          · exact pesoTf_nonneg hV _ _
          · exact le_refl 0
      have hist := sup_mem_of_nonempty hIne
      have hQr : (Q'.card : ℝ) ≤ B := by exact_mod_cast hQB
      have hpow : ((Q'.card ^ I'.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) ≤
          (1 + (B : ℝ)) ^ O.J.card * (O.nA + 1 : ℝ) ^ O.J.card := by
        push_cast
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        calc (Q'.card : ℝ) ^ I'.card ≤ (1 + (B : ℝ)) ^ I'.card :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
          _ ≤ (1 + (B : ℝ)) ^ O.J.card :=
              pow_le_pow_right₀ (by have : (0 : ℝ) ≤ B := Nat.cast_nonneg _; linarith)
                (Finset.card_le_card hIJ)
      have hexp : Real.exp (-lam O.α O.x (I'.sup id) / 4) ≤ Real.exp (-Λ / 4) := by
        apply Real.exp_le_exp.mpr
        have := hlam _ (hIJ hist); linarith
      have hbound : 2 * (Q'.card : ℝ) + ((Q'.card ^ I'.card * (O.nA + 1) ^ O.J.card : ℕ) : ℝ) *
          Real.exp (-lam O.α O.x (I'.sup id) / 4) ≤ K0 := by
        rw [hK0]
        have h1 := mul_le_mul hpow hexp (Real.exp_pos _).le (by positivity)
        nlinarith
      exact hle.trans (hnc.trans hbound)
  rw [hstep2]
  calc 16 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∑ S : Finset O.J, ∑ b ∈ Afam O.α O.x O.J,
        ∑ l : O.J → Fin (O.nA + 1), O.wS s'.1.2.2 S b * (if O.admBS Dd s'.1 S l b then 1 else 0)
      ≤ 16 / ((O.nA + 1 : ℝ) ^ O.J.card) * ∑ _S : Finset O.J, K0 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun S _ => hstep3 S)) (by positivity)
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
          nsmul_eq_mul, hK0]
        push_cast
        field_simp

open Classical in
/-- A parte crua das escolhas que guardam algum primo (`S ≠ ∅`), com qualquer I. -/
noncomputable def kBrutoSany (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if c.2 = ∅ then 0 else O.kBruto Dd s c s'

theorem norm_kBrutoSany_le {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoSany Dd s c s'‖ ≤ ‖O.transK (Kbr O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kBrutoSany
  rw [kBruto_eq_transK H]
  split_ifs <;> simp

open Classical in
theorem pont_brutoSany {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha)
    (s' : O.SM Dd B) :
    ‖O.kBrutoSany Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
        (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
          1 / O.Vi i) * O.wS s'.1.2.2 c.2 (bPos s.1.2.1 c.1) *
        (if O.condBS s'.1 c s.1.1 (bPos s.1.2.1 c.1) then 1 else 0) := by
  have hw0 := wS_nonneg hV s'.1.2.2 c.2 (bPos s.1.2.1 c.1)
  have hm := medM_pos HS hV s
  have hm' := medM_pos HS hV s'
  have hI0 : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
      1 / O.Vi i := Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hRHS0 : 0 ≤ 1 / ((O.nA + 1 : ℝ) ^ O.J.card) *
      (∏ i ∈ Finset.univ.filter (fun i : O.J => ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2),
        1 / O.Vi i) * O.wS s'.1.2.2 c.2 (bPos s.1.2.1 c.1) *
      (if O.condBS s'.1 c s.1.1 (bPos s.1.2.1 c.1) then 1 else 0) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hI0) hw0) (by split_ifs <;> norm_num)
  by_cases hz : O.kBrutoSany Dd s c s' = 0
  · rw [hz, norm_zero, zero_mul, zero_div]; exact hRHS0
  have hS : c.2.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty] at hn
    apply hz
    unfold kBrutoSany
    rw [if_pos hn]
  have hS' : c.2 ≠ ∅ := Finset.nonempty_iff_ne_empty.mp hS
  have hlink : ¬ (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) := by
    rintro ⟨h, -⟩; exact hS' h
  have hkT : O.kBrutoSany Dd s c s' = O.transK (Kbr O.Y) Dd s.1 c s'.1 := by
    unfold kBrutoSany; rw [if_neg hS', kBruto_eq_transK H, if_neg hlink]
  have hTne : O.transK (Kbr O.Y) Dd s.1 c s'.1 ≠ 0 := by rw [← hkT]; exact hz
  have hcT : O.condT Dd s.1 c s'.1 := by
    by_contra hn; apply hTne; unfold transK; rw [if_neg hn]
  have hval : O.transK (Kbr O.Y) Dd s.1 c s'.1 = (O.pesoR Dd s.1 c s'.1 : ℂ) *
      Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
        (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) := by
    unfold transK; rw [if_pos hcT]
  have hKne : Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) ≠ 0 := by
    intro h0; apply hTne; rw [hval, h0, mul_zero]
  have hf : fase (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1)) = 0 := by
    by_contra hn; apply hKne; unfold Kbr; rw [if_neg (fun h => hn h.1)]
  have hKle : ‖Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
      (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ ≤ 1 := by
    unfold Kbr; split_ifs <;> simp
  have hcp := coluna_pesoR H HS hV hD s s' c hcT
  obtain ⟨hc, _, _, hdv, hmem, _, _⟩ := hcT
  have hd0 : 0 < prodTup (dPos s.1.2.1 c.1) := prodTup_pos (dPos_mem_Tup (mem_SM s).1 c.1)
  have hdet' : detN s'.1.1 s.1.1 = 2 * (((prodTup (dPos s'.1.2.1 c.1) *
      aProd (bPos s.1.2.1 c.1) : ℕ) : ℤ) - (prodTup s'.1.2.1 : ℤ)) := by
    obtain ⟨m, hm⟩ := hdv
    have hd0' : ((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ) ≠ 0 := by exact_mod_cast hd0.ne'
    rw [hm, Int.mul_ediv_cancel_left _ hd0'] at hf
    unfold fase at hf
    rw [detN_anti, hm, prodTup_split s'.1.2.1 c.1, hc.1]
    push_cast
    linear_combination (-((prodTup (dPos s.1.2.1 c.1) : ℕ) : ℤ)) * hf
  have hcond : O.condBS s'.1 c s.1.1 (bPos s.1.2.1 c.1) := by
    refine ⟨hS, (mem_SM s).2.2, hdet', ?_, bPos_fora_alvo (mem_SM s).1 hc⟩
    intro i hi
    rw [hmem]
    unfold memNova
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
  rw [if_pos hcond, mul_one, hkT, hval, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |O.pesoR Dd s.1 c s'.1| * ‖Kbr O.Y (detN s.1.1 s'.1.1 / (prodTup (dPos s.1.2.1 c.1) : ℤ))
          (aProd (bPos s'.1.2.1 c.1)) (aProd (bPos s.1.2.1 c.1))‖ * O.medM s.1 / O.medM s'.1
      ≤ |O.pesoR Dd s.1 c s'.1| * O.medM s.1 / O.medM s'.1 := by
        apply div_le_div_of_nonneg_right _ hm'.le
        have := mul_le_mul_of_nonneg_left hKle (abs_nonneg (O.pesoR Dd s.1 c s'.1))
        rw [mul_one] at this
        exact mul_le_mul_of_nonneg_right this hm.le
    _ ≤ _ := by unfold wS; exact hcp

open Classical in
/-- **A coluna com ganho das escolhas que guardam algum primo** (qualquer I): o primo guardado
`b_{i*}` fixa a reta da fonte; o fator `∏(1 + 1/V_i)` vem dos conjuntos I de primos que voltam. -/
theorem coluna_brutoSany {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (s' : O.SM Dd B) :
    ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoSany Dd s c s'‖ * O.medM s.1 / O.medM s'.1 ≤
      (∏ i : O.J, (1 + 1 / O.Vi i)) * (2 ^ O.J.card * 16 *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) := by
  have hk0 : (0 : ℝ) < (O.nA + 1 : ℝ) ^ O.J.card := by positivity
  have he0 := Real.exp_pos (-Λ / 4)
  have hPV : 0 ≤ ∏ i : O.J, (1 + 1 / O.Vi i) :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hRHS0 : 0 ≤ (∏ i : O.J, (1 + 1 / O.Vi i)) * (2 ^ O.J.card * 16 *
      (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) :=
    mul_nonneg hPV (by positivity)
  by_cases hgood : O.bomL (s'.1.1, s'.1.2.1)
  swap
  · have h0 : ∀ s c, O.kBrutoSany Dd s c s' = 0 := by
      intro s c
      have := norm_kBrutoSany_le H s c s'
      have h2 : O.transK (Kbr O.Y) Dd s.1 c s'.1 = 0 := by
        unfold transK; rw [if_neg (fun h => hgood h.2.2.2.2.2.2)]
      rw [h2, norm_zero] at this
      exact norm_le_zero_iff.mp this
    simp only [h0, norm_zero, zero_mul, zero_div, Finset.sum_const_zero]
    exact hRHS0
  have hv'cop : Nat.Coprime s'.1.1.1 s'.1.1.2 := (mem_SM s').2.2
  have hX1 : 1 ≤ ⌈Dd * O.Y * O.M⌉₊ := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hcx := caixaV_limites hDYM
  have hv'box : s'.1.1 ∈ O.caixaV Dd := SM_caixa s'
  have hXv' : ⌈Dd * O.Y * O.M⌉₊ ≤ s'.1.1.1 := (hcx s'.1.1 hv'box).1
  have hsomaI : ∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i = ∏ i : O.J, (1 + 1 / O.Vi i) := by
    rw [Finset.prod_one_add, Finset.powerset_univ]
  have hcada : ∀ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kBrutoSany Dd s c s'‖ * O.medM s.1 /
      O.medM s'.1 ≤ (∏ i : O.J, (1 + 1 / O.Vi i)) *
        ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b * 16 *
          (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) := by
    intro c
    refine (soma_fontes_abst s' c (fun s => ‖O.kBrutoSany Dd s c s'‖ * O.medM s.1 / O.medM s'.1)
      ?_ ?_ (fun y => 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ y.2.2, 1 / O.Vi i) *
        O.wS s'.1.2.2 c.2 y.2.1 * (if O.condBS s'.1 c y.1 y.2.1 then 1 else 0))
      ?_ ?_).trans ?_
    · intro s; have := medM_pos HS hV s; have := medM_pos HS hV s'; positivity
    · intro s h
      have hne : O.transK (Kbr O.Y) Dd s.1 c s'.1 ≠ 0 := by
        intro h0; apply h
        have := norm_kBrutoSany_le H s c s'
        rw [h0, norm_zero] at this
        rw [le_antisymm this (norm_nonneg _), zero_mul, zero_div]
      unfold transK at hne
      split_ifs at hne with hcT
      · have hpR : O.pesoR Dd s.1 c s'.1 ≠ 0 := by intro h0; apply hne; rw [h0]; simp
        exact ⟨hcT.1, hcT.2.2.2.2.1, lin_de_pesoR s.1 c s'.1 hpR⟩
      · exact absurd rfl hne
    · intro y
      exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
        (Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity))) (wS_nonneg hV _ _ _))
        (by split_ifs <;> norm_num)
    · intro s
      exact pont_brutoSany H HS hV hD s c s'
    · rw [Finset.sum_product, Finset.sum_comm, Finset.sum_product]
      have hin : ∀ b, ∑ v ∈ O.caixaV Dd, (if O.condBS s'.1 c v b then (1 : ℝ) else 0) ≤
          16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) := by
        intro b
        by_cases ha : O.admBS Dd s'.1 c.2 c.1 b
        · rw [if_pos ha, mul_one, Finset.sum_boole]
          have hsub : (O.caixaV Dd).filter (fun v => O.condBS s'.1 c v b) ⊆
              (O.caixaV Dd).filter (fun v => detN s'.1.1 v = 2 * (((prodTup (dPos s'.1.2.1 c.1) *
                aProd b : ℕ) : ℤ) - (prodTup s'.1.2.1 : ℤ))) := by
            intro v hv
            rw [Finset.mem_filter] at hv ⊢
            exact ⟨hv.1, hv.2.2.2.1⟩
          have hc16 := card_alvos_det hv'cop hX1 hXv' (O.caixaV Dd) ⌈Dd * O.Y * O.M⌉₊ hcx
            (2 * (((prodTup (dPos s'.1.2.1 c.1) * aProd b : ℕ) : ℤ) - (prodTup s'.1.2.1 : ℤ)))
          have := (Finset.card_le_card hsub).trans hc16
          exact_mod_cast this
        · rw [if_neg ha, mul_zero]
          apply le_of_eq
          refine Finset.sum_eq_zero (fun v hv => ?_)
          rw [if_neg (fun h => ha (by unfold admBS; exact ⟨v, hv, h⟩))]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun b _ => ?_)
      calc ∑ I ∈ (Finset.univ : Finset (Finset O.J)), ∑ v ∈ O.caixaV Dd,
            1 / ((O.nA + 1 : ℝ) ^ O.J.card) * (∏ i ∈ I, 1 / O.Vi i) * O.wS s'.1.2.2 c.2 b *
              (if O.condBS s'.1 c v b then 1 else 0)
          = (∑ I : Finset O.J, ∏ i ∈ I, 1 / O.Vi i) *
              (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b *
                ∑ v ∈ O.caixaV Dd, (if O.condBS s'.1 c v b then (1 : ℝ) else 0)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl (fun I _ => ?_)
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun v _ => ?_)
            ring
        _ ≤ (∏ i : O.J, (1 + 1 / O.Vi i)) *
              (1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b *
                (16 * (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0))) := by
            rw [hsomaI]
            apply mul_le_mul_of_nonneg_left _ hPV
            exact mul_le_mul_of_nonneg_left (hin b) (mul_nonneg (by positivity) (wS_nonneg hV _ _ _))
        _ = _ := by ring
  rw [Finset.sum_comm]
  calc ∑ c : O.Escolha, ∑ s : O.SM Dd B, ‖O.kBrutoSany Dd s c s'‖ * O.medM s.1 / O.medM s'.1
      ≤ ∑ c : O.Escolha, (∏ i : O.J, (1 + 1 / O.Vi i)) *
          ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b * 16 *
            (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) :=
        Finset.sum_le_sum (fun c _ => hcada c)
    _ = (∏ i : O.J, (1 + 1 / O.Vi i)) * ∑ c : O.Escolha,
          ∑ b ∈ Afam O.α O.x O.J, 1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.wS s'.1.2.2 c.2 b * 16 *
            (if O.admBS Dd s'.1 c.2 c.1 b then 1 else 0) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (soma_escolhasS HS hV hDYM hΛ hlam s' hgood) hPV

/-! ## A norma refinada da parte crua: cada lado com ganho contra um lado O(1) -/

open Classical in
/-- A parte crua das escolhas que não guardam primo (`S = ∅`). -/
noncomputable def kBrutoS0 (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if c.2 = ∅ then O.kBruto Dd s c s' else 0

theorem kBruto_S0_Sany {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    O.kBruto Dd s c s' = O.kBrutoS0 Dd s c s' + O.kBrutoSany Dd s c s' := by
  classical
  unfold kBrutoS0 kBrutoSany
  split_ifs <;> ring

theorem norm_kBrutoS0_I {Dd : ℝ} {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoS0 Dd s c s'‖ ≤ ‖O.kBrutoI Dd s c s'‖ := by
  classical
  unfold kBrutoS0 kBrutoI
  by_cases hc : c.2 = ∅
  · rw [if_pos hc]
    by_cases hp : ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
    · rw [if_pos hp]
    · rw [if_neg hp]
      have : O.kBruto Dd s c s' = 0 := by
        unfold kBruto; rw [if_pos ⟨hc, fun i hi => hp ⟨i, hi⟩⟩]
      rw [this]
  · rw [if_neg hc, norm_zero]; exact norm_nonneg _

theorem norm_kBrutoS0_T {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoS0 Dd s c s'‖ ≤ ‖O.transKS0 (Kbr O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kBrutoS0 transKS0
  by_cases hc : c.2 = ∅
  · rw [if_pos hc, if_pos hc, kBruto_eq_transK H]
    split_ifs <;> simp
  · rw [if_neg hc, if_neg hc]

theorem norm_kBrutoSany_IT {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) {Dd : ℝ} {B : ℕ}
    (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) :
    ‖O.kBrutoSany Dd s c s'‖ ≤ ‖O.kBrutoI Dd s c s'‖ + ‖O.transKI0 (Kbr O.Y) Dd s.1 c s'.1‖ := by
  classical
  unfold kBrutoSany
  by_cases hc : c.2 = ∅
  · rw [if_pos hc, norm_zero]; positivity
  · rw [if_neg hc]
    by_cases hp : ∃ i : O.J, ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2
    · have : O.kBrutoI Dd s c s' = O.kBruto Dd s c s' := by unfold kBrutoI; rw [if_pos hp]
      rw [this]
      have := norm_nonneg (O.transKI0 (Kbr O.Y) Dd s.1 c s'.1)
      linarith
    · have hlink : ¬ (c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2) :=
        fun h => hc h.1
      have e1 : O.kBruto Dd s c s' = O.transKI0 (Kbr O.Y) Dd s.1 c s'.1 := by
        rw [kBruto_eq_transK H, if_neg hlink]
        unfold transKI0; rw [if_neg hp]
      rw [e1]
      have := norm_nonneg (O.kBrutoI Dd s c s')
      linarith

open Classical in
/-- **A norma refinada da parte crua das arestas ligadas** (Lichtman (11.13): cada lado com ganho
contra um lado O_k(1), sem o tamanho da memória): kBruto = [S = ∅] + [S ≠ ∅]; a primeira parte tem
linha com ganho (algum primo volta) e coluna O(1); a segunda tem linha O(1) + ganho e coluna com
ganho (o primo guardado fixa a reta da fonte). -/
theorem norma_bruto2 {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 0 < Dd * O.Y * O.M)
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.kBruto Dd s c s') u) ≤
      2 * ((2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
              (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) *
            (16 * 1 * ∏ i : O.J, (1 + 1 / O.Vi i)) +
          (2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
              (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) +
            2 ^ O.J.card * (16 * 1)) *
          ((∏ i : O.J, (1 + 1 / O.Vi i)) * (2 ^ O.J.card * 16 *
            (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))))) *
        norma2 (fun s => O.medM s.1) u := by
  have hm : ∀ s : O.SM Dd B, 0 < O.medM s.1 := fun s => medM_pos HS hV s
  have hKs : ∀ t a b, Kbr O.Y t a b ≠ 0 → |(t : ℝ)| < 9 * O.Y := fun t a b h => Kbr_supp h
  have he0 := Real.exp_pos (-Λ / 4)
  have hprodV : 0 ≤ ∏ i ∈ O.J, (1 + 1 / O.Vi i) :=
    Finset.prod_nonneg (fun i hi => by have := hV i hi; positivity)
  have hprodV' : 0 ≤ ∏ i : O.J, (1 + 1 / O.Vi i) :=
    Finset.prod_nonneg (fun i _ => by have := hV i i.2; positivity)
  have hG0 : 0 ≤ 2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4) := by
    positivity
  set G := 2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4) with hG
  have hRI0 : 0 ≤ 2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) * G :=
    mul_nonneg (mul_nonneg (by positivity) hprodV) hG0
  -- a parte que não guarda primo
  have h1 : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kBrutoS0 Dd s c s') u) ≤
      (2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) * G) *
      (16 * 1 * ∏ i : O.J, (1 + 1 / O.Vi i)) * norma2 (fun s => O.medM s.1) u := by
    intro u
    refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _ hRI0 ?_ ?_ u
    · intro s
      simp only [mul_one]
      calc ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoS0 Dd s c s'‖
          ≤ ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoI Dd s c s'‖ :=
            Finset.sum_le_sum (fun s' _ => Finset.sum_le_sum (fun c _ => norm_kBrutoS0_I s c s'))
        _ ≤ _ := linha_brutoI H HS hV hD hDYM hΛ hlam s
    · intro s'
      simp only [mul_one]
      calc ∑ s : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoS0 Dd s c s'‖ * O.medM s.1 / O.medM s'.1
          ≤ ∑ s : O.SM Dd B, ∑ c : O.Escolha,
              ‖O.transKS0 (Kbr O.Y) Dd s.1 c s'.1‖ * O.medM s.1 / O.medM s'.1 := by
            refine Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun c _ => ?_))
            apply div_le_div_of_nonneg_right _ (hm s').le
            exact mul_le_mul_of_nonneg_right (norm_kBrutoS0_T H s c s') (hm s).le
        _ ≤ 16 * 1 * ∏ i : O.J, (1 + 1 / O.Vi i) :=
            coluna_transKS0 H HS hV hD hDYM (Kbr O.Y) hKs (fun a b => soma_Kbr_neg a b) s'
        _ = _ := by ring
  -- a parte que guarda algum primo
  have h2 : ∀ u : O.SM Dd B → ℂ, norma2 (fun s => O.medM s.1)
      (opK (fun s c s' => O.kBrutoSany Dd s c s') u) ≤
      (2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) * G + 2 ^ O.J.card * (16 * 1)) *
      ((∏ i : O.J, (1 + 1 / O.Vi i)) * (2 ^ O.J.card * 16 * G)) *
      norma2 (fun s => O.medM s.1) u := by
    intro u
    refine schur_opK hm (w := fun _ => (1 : ℝ)) (fun _ => one_pos) _
      (add_nonneg hRI0 (by positivity)) ?_ ?_ u
    · intro s
      simp only [mul_one]
      calc ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoSany Dd s c s'‖
          ≤ ∑ s' : O.SM Dd B, ∑ c : O.Escolha,
              (‖O.kBrutoI Dd s c s'‖ + ‖O.transKI0 (Kbr O.Y) Dd s.1 c s'.1‖) :=
            Finset.sum_le_sum (fun s' _ => Finset.sum_le_sum (fun c _ =>
              norm_kBrutoSany_IT H s c s'))
        _ = ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.kBrutoI Dd s c s'‖ +
            ∑ s' : O.SM Dd B, ∑ c : O.Escolha, ‖O.transKI0 (Kbr O.Y) Dd s.1 c s'.1‖ := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun s' _ => ?_)
            rw [← Finset.sum_add_distrib]
        _ ≤ 2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
              (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) +
              2 ^ O.J.card * (16 * 1) :=
            add_le_add (linha_brutoI H HS hV hD hDYM hΛ hlam s)
              (linha_transKI0 H HS hV hD hDYM (Kbr O.Y) hKs (fun a b => soma_Kbr a b) s)
        _ = _ := by rw [hG]; ring
    · intro s'
      simp only [mul_one]
      exact coluna_brutoSany H HS hV hD hDYM hΛ hlam s'
  have hsplit : ∀ s, opK (fun s c s' => O.kBruto Dd s c s') u s =
      ∑ j : Fin 2, ![opK (fun s c s' => O.kBrutoS0 Dd s c s') u s,
        opK (fun s c s' => O.kBrutoSany Dd s c s') u s] j := by
    intro s
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    unfold opK
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    simp only []
    rw [kBruto_S0_Sany]; ring
  unfold norma2
  simp_rw [hsplit]
  have hcs := norma2_soma_le (fun s : O.SM Dd B => O.medM s.1) (fun s => (hm s).le)
    (Finset.univ : Finset (Fin 2))
    (fun j s => ![opK (fun s c s' => O.kBrutoS0 Dd s c s') u s,
        opK (fun s c s' => O.kBrutoSany Dd s c s') u s] j)
  refine hcs.trans ?_
  rw [Fin.sum_univ_two, Finset.card_univ, Fintype.card_fin]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
  have e1 := h1 u
  have e2 := h2 u
  unfold norma2 at e1 e2
  push_cast
  nlinarith [e1, e2]

section defsRho2
variable (O : DadosOp)

/-- O quadrado da norma refinada da parte crua das ligadas (`norma_bruto2`). -/
noncomputable def rhoBruto2 (B : ℕ) (Λ : ℝ) : ℝ :=
  2 * ((2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
          (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4))) *
        (16 * 1 * ∏ i : O.J, (1 + 1 / O.Vi i)) +
      (2 ^ O.J.card * 16 * (∏ i ∈ O.J, (1 + 1 / O.Vi i)) *
          (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)) +
        2 ^ O.J.card * (16 * 1)) *
      ((∏ i : O.J, (1 + 1 / O.Vi i)) * (2 ^ O.J.card * 16 *
        (2 * B / (O.nA + 1 : ℝ) ^ O.J.card + (1 + (B : ℝ)) ^ O.J.card * Real.exp (-Λ / 4)))))

end defsRho2

/-- **A hipótese hK de `momento_medio_le` com a parte crua refinada**: ‖E‖² ≤ 3(ρ_limpa + ρ_crua2 +
ρ_maior), onde ρ_crua2 é O_k(1) vezes (2B/(nA+1)^k + (1+B)^k e^{−Λ/4}). -/
theorem hK_explicita2 {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 1 ≤ Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {N : ℕ} (hN : 1 ≤ N) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((N : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y)
    {Pmin : ℝ} (hP0 : 0 < Pmin) (hPmin : ∀ i ∈ O.J, ∀ p ∈ Pint O.α O.x i, Pmin ≤ (p : ℝ))
    {Λ : ℝ} (hΛ : 1 ≤ Λ) (hlam : ∀ i ∈ O.J, Λ ≤ lam O.α O.x i) (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.transM bwMedio Dd s.1 c s'.1) u) ≤
      3 * (O.rhoLimpa N Ξ + O.rhoBruto2 B Λ + O.rhoMaior B Pmin) *
        norma2 (fun s => O.medM s.1) u := by
  have hDYM0 : 0 < Dd * O.Y * O.M := by linarith
  exact hK_de_partes H HS hV
    (fun u => norma_limpa H HS hV hD hDYM hY1 hN hΞ hδ u)
    (fun u => norma_bruto2 H HS hV hD hDYM0 hΛ hlam u)
    (fun u => norma_maior H HS hV hD hDYM0 hY1 hP0 hPmin u) u

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.linha_transKI0
#print axioms H1Lichtman.DadosOp.coluna_transKS0
#print axioms H1Lichtman.DadosOp.soma_escolhasS
#print axioms H1Lichtman.DadosOp.coluna_brutoSany
#print axioms H1Lichtman.DadosOp.norma_bruto2
#print axioms H1Lichtman.DadosOp.hK_explicita2
