/-
# Crescimento de L(s, χ) e de ζ(s) na faixa crítica   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo dá cotas polinomiais para
  L(s, χ) (χ ≠ 1) e para (s − 1)ζ(s) em Re s > 0, por soma por partes e pelo teorema da identidade.

DEFINIÇÕES
  serieA χ s = Σ_{n≥0} S(n+1)·((n+1)^{−s} − (n+2)^{−s}),  S(N) = Σ_{m≤N} χ(m).
  eTerm s n  = (1 − s)(n+1)^{−s} − (n+2)^{1−s} + (n+1)^{1−s}.
  G1 s       = 1 − Σ_{n≥0} eTerm s n   (= (s − 1)ζ(s) em Re s > 0, s ≠ 1).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `norm_cpow_dif_le`    : |b^{−s} − a^{−s}| ≤ |s|·a^{−σ−1}·(b − a)   (0 < a ≤ b, σ > −1).
  * `norm_soma_char_le`   : χ ≠ 1 ⟹ |Σ_{m<N} χ(m)| ≤ q.
  * `serieA_eq_LFunction` : χ ≠ 1, Re s > 0 ⟹ serieA χ s = L(s, χ).
  * `norm_LFunction_faixa`: χ ≠ 1, Re s = σ > 0 ⟹ |L(s, χ)| ≤ q·|s|·(1 + 1/σ).
  * `G1_eq`               : Re s > 0, s ≠ 1 ⟹ G1 s = (s − 1)ζ(s);  `G1_one` : G1 1 = 1.
  * `norm_G1_le`          : Re s = σ > 0 ⟹ |G1 s| ≤ 1 + |s|·|1 − s|·(1 + 1/σ).
  * `differentiableOn_G1` : G1 é holomorfa em Re s > 0.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1GRHBase
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

open Complex Filter Topology

namespace H1Lichtman

/-! ## 1. Diferenças de potências -/

theorem hasDerivAt_ofReal_cpow {y : ℝ} (hy : 0 < y) (c : ℂ) :
    HasDerivAt (fun u : ℝ => ((u : ℂ)) ^ c) (c * (y : ℂ) ^ (c - 1)) y := by
  have h : (y : ℂ) ∈ slitPlane := ofReal_mem_slitPlane.mpr hy
  exact (hasStrictDerivAt_cpow_const h).hasDerivAt.comp_ofReal

theorem norm_cpow_dif_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (s : ℂ) (hσ : -1 < s.re) :
    ‖((b : ℂ)) ^ (-s) - ((a : ℂ)) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) * (b - a) := by
  have hderiv : ∀ x ∈ Set.Icc a b, HasDerivWithinAt (fun u : ℝ => ((u : ℂ)) ^ (-s))
      (-s * (x : ℂ) ^ (-s - 1)) (Set.Icc a b) x := fun x hx =>
    (hasDerivAt_ofReal_cpow (lt_of_lt_of_le ha hx.1) (-s)).hasDerivWithinAt
  have hbound : ∀ x ∈ Set.Ico a b, ‖-s * (x : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * a ^ (-s.re - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_of_lt_of_le ha hx.1
    rw [norm_mul, norm_neg, norm_cpow_eq_rpow_re_of_pos hx0]
    have e : (-s - 1).re = -s.re - 1 := by simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos ha hx.1 (by linarith))
      (norm_nonneg _)
  exact norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound b ⟨hab, le_refl b⟩

/-- `|(n+1)^{-s} − (n+2)^{-s}| ≤ |s|·(n+1)^{-σ-1}`. -/
theorem norm_dif_consec_le (n : ℕ) (s : ℂ) (hσ : -1 < s.re) :
    ‖(((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s)‖
      ≤ ‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1) := by
  have h := norm_cpow_dif_le (a := (n : ℝ) + 1) (b := (n : ℝ) + 2) (by positivity) (by linarith) s hσ
  rw [norm_sub_rev] at h
  have e : ((n : ℝ) + 2) - ((n : ℝ) + 1) = 1 := by ring
  rw [e, mul_one] at h
  exact h

/-! ## 2. Somas parciais de um caráter não trivial -/

theorem soma_range_eq_univ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∑ m ∈ Finset.range q, χ (m : ZMod q) = ∑ a : ZMod q, χ a := by
  refine Finset.sum_nbij' (fun m => (m : ZMod q)) (fun a => a.val) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact Finset.mem_univ _
  · intro a _; exact Finset.mem_range.mpr (ZMod.val_lt a)
  · intro m hm
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hm)]
  · intro a _; simp [ZMod.natCast_zmod_val]
  · intro m _; rfl

theorem soma_Ico_periodo {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ∑ m ∈ Finset.Ico N (N + q), χ (m : ZMod q) = 0 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  induction N with
  | zero =>
    rw [zero_add, ← Finset.range_eq_Ico, soma_range_eq_univ]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  | succ n ih =>
    have h1 := Finset.sum_eq_sum_Ico_succ_bot (show n < n + q by omega)
      (fun m => χ (m : ZMod q))
    have h2 := Finset.sum_Ico_succ_top (show n + 1 ≤ n + q by omega) (fun m => χ (m : ZMod q))
    have e : n + 1 + q = n + q + 1 := by ring
    have hc : ((n + q : ℕ) : ZMod q) = (n : ZMod q) := by simp
    rw [e, h2, hc]
    rw [h1] at ih
    linear_combination ih

theorem norm_soma_char_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ m ∈ Finset.range N, χ (m : ZMod q)‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    by_cases hN : N < q
    · calc ‖∑ m ∈ Finset.range N, χ (m : ZMod q)‖
          ≤ ∑ m ∈ Finset.range N, ‖χ (m : ZMod q)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ Finset.range N, (1 : ℝ) :=
            Finset.sum_le_sum fun m _ => DirichletCharacter.norm_le_one χ _
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · push Not at hN
      have e : ∑ m ∈ Finset.range N, χ (m : ZMod q) = ∑ m ∈ Finset.range (N - q), χ (m : ZMod q) := by
        rw [← Finset.sum_range_add_sum_Ico _ (show N - q ≤ N by omega)]
        have e2 : N = N - q + q := by omega
        conv_lhs => rw [show Finset.Ico (N - q) N = Finset.Ico (N - q) (N - q + q) by rw [← e2]]
        rw [soma_Ico_periodo χ hχ (N - q), add_zero]
      rw [e]
      exact ih (N - q) (by have := NeZero.ne q; omega)

/-! ## 3. A série de soma por partes -/

/-- `S(N) = Σ_{m ≤ N} χ(m)`. -/
noncomputable def somaS {q : ℕ} (χ : DirichletCharacter ℂ q) (N : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (N + 1), χ (m : ZMod q)

noncomputable def termoA {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) (n : ℕ) : ℂ :=
  somaS χ (n + 1) * ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 2 : ℝ) : ℂ) ^ (-s))

noncomputable def serieA {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  ∑' n : ℕ, termoA χ s n

theorem norm_termoA_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ)
    (hσ : -1 < s.re) (n : ℕ) :
    ‖termoA χ s n‖ ≤ q * (‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) := by
  unfold termoA somaS
  rw [norm_mul]
  exact mul_le_mul (norm_soma_char_le χ hχ _) (norm_dif_consec_le n s hσ) (norm_nonneg _)
    (Nat.cast_nonneg _)

theorem char_zero_de_ne_one {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    χ (0 : ZMod q) = 0 := by
  have hq : q ≠ 1 := by
    rintro rfl
    exact hχ (Subsingleton.elim _ _)
  apply MulChar.map_nonunit
  rw [isUnit_zero_iff]
  haveI : Fact (1 < q) := ⟨by have := NeZero.ne q; omega⟩
  exact zero_ne_one

/-- Soma por partes, forma exata. -/
theorem soma_partes {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, χ ((n + 1 : ℕ) : ZMod q) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)
      = ∑ n ∈ Finset.range N, termoA χ s n + somaS χ N * (((N : ℝ) + 1 : ℝ) : ℂ) ^ (-s) := by
  induction N with
  | zero =>
    simp [somaS, char_zero_de_ne_one χ hχ]
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    unfold termoA
    have hS : somaS χ (N + 1) = somaS χ N + χ ((N + 1 : ℕ) : ZMod q) := by
      unfold somaS; rw [Finset.sum_range_succ]
    rw [hS]
    push_cast
    ring

theorem summable_termoA {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hσ : 0 < s.re) : Summable (fun n => ‖termoA χ s n‖) := by
  have hs := summable_rpow (σ := s.re + 1) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((hs.mul_left (‖s‖)).mul_left (q : ℝ))
  have := norm_termoA_le χ hχ s (by linarith) n
  simpa [neg_add', sub_eq_add_neg, add_comm] using this

theorem serieA_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 1 < s.re) : serieA χ s = LSeries (fun n => χ n) s := by
  have hσ : 0 < s.re := by linarith
  -- Q(N) → serieA
  have hQ : Tendsto (fun N => ∑ n ∈ Finset.range N, termoA χ s n) atTop (𝓝 (serieA χ s)) :=
    ((summable_termoA χ hχ hσ).of_norm).hasSum.tendsto_sum_nat
  -- P(N) → LSeries
  have hLS : LSeriesSummable (fun n => χ n) s := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs
  have hP0 : HasSum (fun n => LSeries.term (fun n => χ n) s (n + 1)) (LSeries (fun n => χ n) s) := by
    have h0 : HasSum (fun n => LSeries.term (fun n => χ n) s n) (LSeries (fun n => χ n) s) :=
      hLS.LSeriesHasSum
    have h1 := (hasSum_nat_add_iff' 1).mpr h0
    simp only [Finset.range_one, Finset.sum_singleton, LSeries.term_zero, sub_zero] at h1
    exact h1
  have hP : Tendsto (fun N => ∑ n ∈ Finset.range N,
      χ ((n + 1 : ℕ) : ZMod q) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries (fun n => χ n) s)) := by
    refine hP0.tendsto_sum_nat.congr fun N => Finset.sum_congr rfl fun n _ => ?_
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n)]
    push_cast
    rw [div_eq_mul_inv, ← cpow_neg]
  -- o termo de borda → 0
  have hB : Tendsto (fun N : ℕ => somaS χ N * (((N : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun N : ℕ => (q : ℝ) * ((N : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-s.re)) atTop (𝓝 0) := by
        have := (tendsto_rpow_neg_atTop hσ).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
        exact this
      simpa using h1.const_mul (q : ℝ)
    refine squeeze_zero_norm (fun N => ?_) hlim
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have : (-s).re = -s.re := by simp
    rw [this]
    exact mul_le_mul_of_nonneg_right (norm_soma_char_le χ hχ (N + 1)) (Real.rpow_nonneg (by positivity) _)
  have hsum := hQ.add hB
  rw [add_zero] at hsum
  have hP' : Tendsto (fun N => ∑ n ∈ Finset.range N, termoA χ s n +
      somaS χ N * (((N : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) atTop (𝓝 (LSeries (fun n => χ n) s)) :=
    hP.congr fun N => soma_partes χ hχ s N
  exact tendsto_nhds_unique hsum hP'

theorem differentiableAt_serieA {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s₀ : ℂ}
    (hs₀ : 0 < s₀.re) : DifferentiableAt ℂ (serieA χ) s₀ := by
  set U : Set ℂ := {s | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀U : s₀ ∈ U := ⟨by linarith, by linarith⟩
  have hsum := summable_rpow (σ := s₀.re / 2 + 1) (by linarith)
  have hD : DifferentiableOn ℂ (fun s => ∑' n : ℕ, termoA χ s n) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((hsum.mul_left (‖s₀‖ + 1)).mul_left (q : ℝ)) (fun n => ?_) hUo (fun n s hs => ?_)
    · intro s _
      unfold termoA
      refine DifferentiableAt.differentiableWithinAt ?_
      refine (DifferentiableAt.const_mul ?_ _)
      refine DifferentiableAt.sub ?_ ?_
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          exact_mod_cast (show ((n : ℝ) + 1) ≠ 0 by positivity)))
      · exact (differentiableAt_id.neg).const_cpow (Or.inl (by
          exact_mod_cast (show ((n : ℝ) + 2) ≠ 0 by positivity)))
    · have h1 := norm_termoA_le χ hχ s (by linarith [hs.1]) n
      refine h1.trans ?_
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul hs.2.le _ (Real.rpow_nonneg (by positivity) _) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [hs.1]
  exact (hD.differentiableAt (hUo.mem_nhds hs₀U))

theorem serieA_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : serieA χ s = χ.LFunction s := by
  set U : Set ℂ := {s | 0 < s.re} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hA : AnalyticOnNhd ℂ (serieA χ) U :=
    DifferentiableOn.analyticOnNhd (f := serieA χ)
      (fun z hz => (differentiableAt_serieA χ hχ hz).differentiableWithinAt) hUo
  have hL : AnalyticOnNhd ℂ χ.LFunction U :=
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn).analyticOnNhd hUo
  have hconv : IsPreconnected U := (convex_halfSpace_re_gt 0).isPreconnected
  have h2 : (2 : ℂ) ∈ U := by simp [hU]
  have hev : serieA χ =ᶠ[𝓝 (2 : ℂ)] χ.LFunction := by
    have ho : IsOpen {s : ℂ | 1 < s.re} := isOpen_lt continuous_const continuous_re
    filter_upwards [ho.mem_nhds (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    rw [serieA_eq_LSeries χ hχ hz, DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hA.eqOn_of_preconnected_of_eventuallyEq hL hconv h2 hev hs

/-- **Crescimento de L(s, χ)**, χ ≠ 1, em Re s > 0. -/
theorem norm_LFunction_faixa {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) : ‖χ.LFunction s‖ ≤ q * ‖s‖ * (1 + 1 / s.re) := by
  rw [← serieA_eq_LFunction χ hχ hs]
  unfold serieA
  have hsum := summable_termoA χ hχ hs
  have hr := summable_rpow (σ := s.re + 1) (by linarith)
  calc ‖∑' n : ℕ, termoA χ s n‖ ≤ ∑' n : ℕ, ‖termoA χ s n‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' n : ℕ, (q : ℝ) * (‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) := by
        refine hsum.tsum_le_tsum (fun n => ?_) ((hr.mul_left _).mul_left _)
        have := norm_termoA_le χ hχ s (by linarith) n
        simpa [neg_add', sub_eq_add_neg, add_comm] using this
    _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
        rw [tsum_mul_left, tsum_mul_left]; ring
    _ ≤ (q : ℝ) * ‖s‖ * (1 + 1 / s.re) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := tsum_rpow_le (σ := s.re + 1) (by linarith)
        simpa using this

/-! ## 4. A função G1 = (s − 1)ζ(s) -/

noncomputable def eTerm (s : ℂ) (n : ℕ) : ℂ :=
  (1 - s) * (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) - (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s) +
    (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)

noncomputable def G1 (s : ℂ) : ℂ := 1 - ∑' n : ℕ, eTerm s n

theorem norm_eTerm_le (s : ℂ) (hσ : -1 < s.re) (n : ℕ) :
    ‖eTerm s n‖ ≤ ‖1 - s‖ * (‖s‖ * ((n : ℝ) + 1) ^ (-s.re - 1)) := by
  set a : ℝ := (n : ℝ) + 1 with ha_def
  have ha : 0 < a := by positivity
  set φ : ℝ → ℂ := fun y => ((y : ℂ)) ^ (1 - s) - (1 - s) * ((a : ℂ)) ^ (-s) * (y : ℂ) with hφ
  have hderiv : ∀ y ∈ Set.Icc a (a + 1), HasDerivWithinAt φ
      ((1 - s) * ((y : ℂ) ^ (-s) - (a : ℂ) ^ (-s))) (Set.Icc a (a + 1)) y := by
    intro y hy
    have hy0 : 0 < y := lt_of_lt_of_le ha hy.1
    have h1 := hasDerivAt_ofReal_cpow hy0 (1 - s)
    have e : (1 - s) - 1 = -s := by ring
    rw [e] at h1
    have h2 : HasDerivAt (fun u : ℝ => (1 - s) * ((a : ℂ)) ^ (-s) * (u : ℂ))
        ((1 - s) * ((a : ℂ)) ^ (-s) * 1) y := by
      have := (hasDerivAt_id (y : ℂ)).comp_ofReal (z := y)
      simpa using this.const_mul ((1 - s) * ((a : ℂ)) ^ (-s))
    have h3 := (h1.sub h2).hasDerivWithinAt (s := Set.Icc a (a + 1))
    convert h3 using 1
    ring
  have hbound : ∀ y ∈ Set.Ico a (a + 1), ‖(1 - s) * ((y : ℂ) ^ (-s) - (a : ℂ) ^ (-s))‖
      ≤ ‖1 - s‖ * (‖s‖ * a ^ (-s.re - 1)) := by
    intro y hy
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := norm_cpow_dif_le ha hy.1 s hσ
    have hy1 : y - a ≤ 1 := by linarith [hy.2]
    have hy0 : 0 ≤ y - a := by linarith [hy.1]
    calc ‖(y : ℂ) ^ (-s) - (a : ℂ) ^ (-s)‖ ≤ ‖s‖ * a ^ (-s.re - 1) * (y - a) := h
      _ ≤ ‖s‖ * a ^ (-s.re - 1) * 1 := by
          apply mul_le_mul_of_nonneg_left hy1 (by positivity)
      _ = ‖s‖ * a ^ (-s.re - 1) := mul_one _
  have h := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound (a + 1)
    ⟨by linarith, le_refl _⟩
  have e : φ (a + 1) - φ a = -eTerm s n := by
    simp only [hφ, eTerm, ha_def]
    push_cast
    ring_nf
  rw [e, norm_neg, show (a + 1 - a) = (1 : ℝ) by ring, mul_one] at h
  exact h

theorem summable_eTerm {s : ℂ} (hσ : 0 < s.re) : Summable (fun n => ‖eTerm s n‖) := by
  have hs := summable_rpow (σ := s.re + 1) (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
    ((hs.mul_left (‖s‖)).mul_left (‖1 - s‖))
  have := norm_eTerm_le s (by linarith) n
  simpa [neg_add', sub_eq_add_neg, add_comm] using this

theorem G1_eq_de_re_gt_one {s : ℂ} (hs : 1 < s.re) : G1 s = (s - 1) * riemannZeta s := by
  have hσ : 0 < s.re := by linarith
  unfold G1
  -- Σ eTerm = (1 − s)ζ(s) + 1
  have hz : HasSum (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsm : Summable (fun n : ℕ => 1 / ((n : ℂ) + 1) ^ s) := by
      have := Complex.summable_one_div_nat_cpow.mpr hs
      exact (summable_nat_add_iff 1).mpr this |>.congr fun n => by push_cast; rfl
    convert hsm.hasSum using 1
    funext n
    push_cast
    rw [cpow_neg, one_div]
  have htel : HasSum (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) -
      (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s)) 1 := by
    have hsm : Summable (fun n : ℕ => (((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) -
        (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s)) := by
      have hb : ∀ n : ℕ, ‖(((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) - (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s)‖
          ≤ ‖s - 1‖ * ((n : ℝ) + 1) ^ (-(s.re - 1) - 1) := by
        intro n
        have h := norm_dif_consec_le n (s - 1) (by simp; linarith)
        simpa [neg_sub] using h
      have hr := summable_rpow (σ := s.re) hs
      refine Summable.of_norm_bounded (hr.mul_left (‖s - 1‖)) (fun n => (hb n).trans ?_)
      apply le_of_eq; congr 2; ring
    refine (hsm.hasSum_iff_tendsto_nat).mpr ?_
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, ((((n : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) -
        (((n : ℝ) + 2 : ℝ) : ℂ) ^ (1 - s)) = 1 - (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s) := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring_nf
    simp_rw [hpart]
    have hlim : Tendsto (fun N : ℕ => (((N : ℝ) + 1 : ℝ) : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun N : ℕ => ((N : ℝ) + 1) ^ (-(s.re - 1))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith)).comp
          (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      refine squeeze_zero_norm (fun N => ?_) h1
      rw [norm_cpow_eq_rpow_re_of_pos (by positivity)]
      apply le_of_eq; congr 1; simp
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub hlim
  have hsum : HasSum (fun n => eTerm s n) ((1 - s) * riemannZeta s + 1) := by
    have := (hz.mul_left (1 - s)).add htel
    convert this using 1
    funext n; unfold eTerm; ring
  rw [hsum.tsum_eq]
  ring

theorem differentiableOn_G1 : DifferentiableOn ℂ G1 {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hs₀' : 0 < s₀.re := hs₀
  set U : Set ℂ := {s | s₀.re / 2 < s.re ∧ ‖s‖ < ‖s₀‖ + 1} with hU
  have hUo : IsOpen U :=
    (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
  have hs₀U : s₀ ∈ U := ⟨by linarith, by linarith⟩
  have hsum := summable_rpow (σ := s₀.re / 2 + 1) (by linarith)
  have hD : DifferentiableOn ℂ (fun s => ∑' n : ℕ, eTerm s n) U := by
    refine differentiableOn_tsum_of_summable_norm
      ((hsum.mul_left (‖s₀‖ + 1)).mul_left (‖s₀‖ + 2)) (fun n => ?_) hUo (fun n s hs => ?_)
    · intro s _
      unfold eTerm
      refine DifferentiableAt.differentiableWithinAt ?_
      have hc1 : (((n : ℝ) + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show ((n : ℝ) + 1) ≠ 0 by positivity)
      have hc2 : (((n : ℝ) + 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show ((n : ℝ) + 2) ≠ 0 by positivity)
      refine DifferentiableAt.add (DifferentiableAt.sub ?_ ?_) ?_
      · exact (differentiableAt_const _ |>.sub differentiableAt_id).mul
          ((differentiableAt_id.neg).const_cpow (Or.inl hc1))
      · exact (differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl hc2)
      · exact (differentiableAt_const _ |>.sub differentiableAt_id).const_cpow (Or.inl hc1)
    · have h1 := norm_eTerm_le s (by linarith [hs.1]) n
      refine h1.trans ?_
      have hn1 : ‖1 - s‖ ≤ ‖s₀‖ + 2 := by
        calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
          _ ≤ ‖s₀‖ + 2 := by simp; linarith [hs.2]
      apply mul_le_mul hn1 _ (by positivity) (by positivity)
      apply mul_le_mul hs.2.le _ (Real.rpow_nonneg (by positivity) _) (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
      linarith [hs.1]
  have hG : DifferentiableAt ℂ G1 s₀ := by
    unfold G1
    exact (differentiableAt_const _).sub (hD.differentiableAt (hUo.mem_nhds hs₀U))
  exact hG.differentiableWithinAt

theorem G1_one : G1 1 = 1 := by
  unfold G1
  have : ∀ n, eTerm 1 n = 0 := by
    intro n; unfold eTerm; simp
  simp [this]

/-- Igualdade em um aberto convexo que contém um ponto onde já se sabe a igualdade numa vizinhança. -/
theorem G1_eq_em {U : Set ℂ} (hUo : IsOpen U) (hUc : Convex ℝ U) (hU0 : ∀ s ∈ U, 0 < s.re)
    (hU1 : ∀ s ∈ U, s ≠ 1) {z₀ : ℂ} (hz₀ : z₀ ∈ U)
    (hev : G1 =ᶠ[𝓝 z₀] fun s => (s - 1) * riemannZeta s) :
    ∀ s ∈ U, G1 s = (s - 1) * riemannZeta s := by
  have hA : AnalyticOnNhd ℂ G1 U :=
    (differentiableOn_G1.mono fun s hs => hU0 s hs).analyticOnNhd hUo
  have hB : AnalyticOnNhd ℂ (fun s => (s - 1) * riemannZeta s) U := by
    refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hUo
    exact ((differentiableAt_id.sub (differentiableAt_const _)).mul
      (differentiableAt_riemannZeta (hU1 s hs))).differentiableWithinAt
  exact fun s hs => hA.eqOn_of_preconnected_of_eventuallyEq hB hUc.isPreconnected hz₀ hev hs

theorem G1_eq {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) : G1 s = (s - 1) * riemannZeta s := by
  have hgt : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 + I) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  have hgt' : {s : ℂ | 1 < s.re} ∈ 𝓝 (2 - I) :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (by simp)
  -- U₊ = {Re > 0, Im > 0}
  have hUp : ∀ s, 0 < s.re → 0 < s.im → G1 s = (s - 1) * riemannZeta s := by
    intro s h1 h2
    refine G1_eq_em (U := {s : ℂ | 0 < s.re ∧ 0 < s.im})
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_gt 0)) (fun s hs => hs.1)
      (fun s hs h => by rw [h] at hs; simp at hs) (z₀ := 2 + I) ⟨by simp, by simp⟩ ?_ s ⟨h1, h2⟩
    filter_upwards [hgt] with z hz using G1_eq_de_re_gt_one hz
  have hUm : ∀ s, 0 < s.re → s.im < 0 → G1 s = (s - 1) * riemannZeta s := by
    intro s h1 h2
    refine G1_eq_em (U := {s : ℂ | 0 < s.re ∧ s.im < 0})
      ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter (isOpen_lt continuous_im (continuous_const (y := (0 : ℝ)))))
      ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_im_lt 0)) (fun s hs => hs.1)
      (fun s hs h => by rw [h] at hs; simp at hs) (z₀ := 2 - I) ⟨by simp, by simp⟩ ?_ s ⟨h1, h2⟩
    filter_upwards [hgt'] with z hz using G1_eq_de_re_gt_one hz
  rcases lt_trichotomy s.im 0 with h | h | h
  · exact hUm s hs h
  · -- s real: 0 < s < 1 ou s > 1
    by_cases hre : 1 < s.re
    · exact G1_eq_de_re_gt_one hre
    · have hre1 : s.re < 1 := by
        rcases lt_or_eq_of_le (not_lt.mp hre) with h' | h'
        · exact h'
        · exfalso; apply hs1; apply Complex.ext <;> simp [h', h]
      -- U₃ = {0 < Re < 1}, igualdade perto de 1/2 + I por U₊
      have hz : (1 / 2 + I : ℂ) ∈ {s : ℂ | 0 < s.re ∧ s.re < 1} := by simp; norm_num
      refine G1_eq_em (U := {s : ℂ | 0 < s.re ∧ s.re < 1})
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter (isOpen_lt continuous_re (continuous_const (y := (1 : ℝ)))))
        ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)) (fun s hs => hs.1)
        (fun s hs h => by rw [h] at hs; simp at hs) hz ?_ s ⟨hs, hre1⟩
      have hop : {s : ℂ | 0 < s.re ∧ 0 < s.im} ∈ 𝓝 (1 / 2 + I : ℂ) :=
        ((isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_re).inter
          (isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im)).mem_nhds (by norm_num)
      filter_upwards [hop] with z hz using hUp z hz.1 hz.2
  · exact hUp s hs h

/-- **Crescimento de G1 = (s − 1)ζ(s)**. -/
theorem norm_G1_le {s : ℂ} (hs : 0 < s.re) : ‖G1 s‖ ≤ 1 + ‖s‖ * ‖1 - s‖ * (1 + 1 / s.re) := by
  unfold G1
  have hsum := summable_eTerm hs
  have hr := summable_rpow (σ := s.re + 1) (by linarith)
  have h1 : ‖∑' n : ℕ, eTerm s n‖ ≤ ‖s‖ * ‖1 - s‖ * (1 + 1 / s.re) := by
    calc ‖∑' n : ℕ, eTerm s n‖ ≤ ∑' n : ℕ, ‖eTerm s n‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' n : ℕ, ‖1 - s‖ * (‖s‖ * ((n : ℝ) + 1) ^ (-(s.re + 1))) := by
          refine hsum.tsum_le_tsum (fun n => ?_) ((hr.mul_left _).mul_left _)
          have := norm_eTerm_le s (by linarith) n
          simpa [neg_add', sub_eq_add_neg, add_comm] using this
      _ = ‖s‖ * ‖1 - s‖ * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-(s.re + 1)) := by
          rw [tsum_mul_left, tsum_mul_left]; ring
      _ ≤ ‖s‖ * ‖1 - s‖ * (1 + 1 / s.re) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := tsum_rpow_le (σ := s.re + 1) (by linarith)
          simpa using this
  calc ‖1 - ∑' n : ℕ, eTerm s n‖ ≤ ‖(1 : ℂ)‖ + ‖∑' n : ℕ, eTerm s n‖ := norm_sub_le _ _
    _ ≤ 1 + ‖s‖ * ‖1 - s‖ * (1 + 1 / s.re) := by simp only [norm_one]; linarith

end H1Lichtman

#print axioms H1Lichtman.norm_soma_char_le
#print axioms H1Lichtman.serieA_eq_LFunction
#print axioms H1Lichtman.norm_LFunction_faixa
#print axioms H1Lichtman.G1_eq
#print axioms H1Lichtman.G1_one
#print axioms H1Lichtman.norm_G1_le
