/-
# BV para μ, parte 2: o Tipo II por Perron e grande crivo, com coeficientes gerais   (15/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 15/12/2026: "BVMoebius é teorema de Murty–Vatwani (Prop. 3), mas não está formalizado
  aqui. faça". Segundo passo: a estimativa do Tipo II de Vaughan, uniforme em y ≤ x, com
  coeficientes α (no lugar do peso b_U de Vaughan) e β (no lugar de Λ), para poder usar μ.

DEFINIÇÕES
  * nenhuma nova (os blocos do Tipo II aparecem por extenso nos enunciados).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `norm_typeII_block_le_perron` : se ‖α(m)‖ ≤ |b_U(m)| e ‖β(r)‖ ≤ 1 para todo m, r, então para
      todo y ∈ [2, x] o bloco Σ_{M<m≤M'} Σ_{U<r≤R, mr≤y} α(m)β(r)χ(mr) é limitado por uma integral
      de Perron que não depende de y, mais 48(log x)²/x³.
  * `sum_dyadic_shell_typeII_le` : numa casca diádica de módulos (D₁, D₂] ⊂ [P₀, Q],
      Σ_d φ(d)⁻¹ Σ_{χ primitivo} sup_{y∈[2,x]} ‖bloco‖
        ≤ 416(log x)⁴·(4Q√x + 3x/√U + x/P₀) + (D₂ − D₁)·48(log x)²/x³.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * O texto é uma cópia adaptada de PaperLib, Sieve/TypeIIPerron (google-deepmind/formal-papers,
    commit 73c76b4, licença Apache-2.0), onde os coeficientes são b_U(m) e Λ(r); aqui são α e β com
    ‖α‖ ≤ |b_U| e ‖β‖ ≤ 1. Usa o grande crivo bilinear `LargeSieve.rectBilinear_largeSieve_le` e o
    núcleo de Perron truncado de TauCeti, compilados com a PaperLib.
-/
import PaperLib.NumberTheory.Sieve.TypeIIPerron
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic
import Mathlib.Tactic

open Finset DirichletCharacter ArithmeticFunction LargeSieve

namespace BVMu

lemma two_le_exp_twenty : (2 : ℝ) ≤ Real.exp 20 :=
  Real.exp_one_gt_two.le.trans (Real.exp_le_exp.mpr (by norm_num))

lemma continuous_cpow_neg_line {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    Continuous fun t : ℝ ↦ (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) :=
  Continuous.const_cpow (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
    (Or.inl (Nat.cast_ne_zero.mpr (by omega)))

lemma norm_natCast_cpow_neg_line_le_one {m : ℕ} (hm : 1 ≤ m) {c : ℝ} (hc : 0 ≤ c)
    (t : ℝ) : ‖(m : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ≤ 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hm, show (-((c : ℂ) + t * Complex.I)).re = -c by simp]
  exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hm) (by linarith)

lemma bddAbove_typeII_blk {d : ℕ} (χ : DirichletCharacter ℂ d) (α β : ℕ → ℂ)
    (U M M' R_max : ℕ) (x : ℝ) :
    BddAbove ((fun y ↦
      ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        α m * β r * χ ((m * r : ℕ) : ZMod d)‖) ''
      Set.Icc 2 x) := by
  refine ⟨∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max, ‖α m‖ * ‖β r‖, ?_⟩
  rintro _ ⟨y, _, rfl⟩
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ ↦
    (norm_sum_le _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun r _ _ ↦ by positivity))).trans
    (Finset.sum_le_sum fun m _ ↦ Finset.sum_le_sum fun r _ ↦ ?_)
  rw [norm_mul, norm_mul]
  exact mul_le_of_le_one_right (by positivity) (χ.norm_le_one _)

/-- Truncated Perron separation on a dyadic block $(M, M'] \times (U, R_{\max}]$: for $x \ge e^{20}$
and any $y \in [2, x]$, the truncated Type II sum is bounded by a $y$-independent vertical integral
over $[-x^5, x^5]$ plus $48 (\log x)^2 / x^3$. -/
theorem norm_typeII_block_le_perron {x : ℝ} (hx : Real.exp 20 ≤ x) {U M M' R_max : ℕ}
    (hU1 : 1 ≤ U) (hUM : U ≤ M) (hM' : M' ≤ 2 * M) (hMR : M * R_max ≤ ⌊x⌋₊)
    (α β : ℕ → ℂ) (hα : ∀ m, ‖α m‖ ≤ |vaughanWeightB (U : ℝ) m|) (hβ : ∀ r, ‖β r‖ ≤ 1)
    {d : ℕ} (χ : DirichletCharacter ℂ d) {y : ℝ} (hy2 : 2 ≤ y) (hyx : y ≤ x) :
    let c : ℝ := 1 / Real.log x
    let T : ℝ := x ^ 5
    let A_blk : ℝ → ℂ := fun t ↦ ∑ m ∈ Ioc M M',
      α m * χ (m : ZMod d) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
    let B_blk : ℝ → ℂ := fun t ↦ ∑ r ∈ Ioc U R_max,
      β r * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
    ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        α m * β r * χ ((m * r : ℕ) : ZMod d)‖ ≤
      (∫ t in (-T)..T, ‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹) +
        48 * (Real.log x) ^ 2 / x ^ 3 := by
  dsimp only
  let N : ℕ := ⌊y⌋₊
  let y' : ℝ := (N : ℝ) + 1 / 2
  let c : ℝ := 1 / Real.log x
  let T : ℝ := x ^ 5
  let A_blk : ℝ → ℂ := fun t ↦ ∑ m ∈ Ioc M M',
    α m * χ (m : ZMod d) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  let B_blk : ℝ → ℂ := fun t ↦ ∑ r ∈ Ioc U R_max,
    β r * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx
  have hT_pos : 0 < T := by dsimp [T]; positivity
  have h_int_nn : 0 ≤ ∫ t in (-T)..T, ‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by positivity
  rcases Nat.eq_zero_or_pos R_max with rfl | hR1
  · rw [show (∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U 0).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
        α m * β r * χ ((m * r : ℕ) : ZMod d)) = 0 from
      Finset.sum_eq_zero fun m _ ↦ by
        rw [Ioc_eq_empty (Nat.not_lt_zero _), filter_empty, sum_empty], norm_zero]
    exact add_nonneg h_int_nn (by positivity)
  have hM_le_x : (M : ℝ) ≤ x :=
    ((Nat.cast_le.mpr ((Nat.le_mul_of_pos_right M hR1).trans hMR)).trans (Nat.floor_le hx_pos.le))
  have hy'_pos : 0 < y' := by dsimp [y']; positivity
  have hy'_le_2x : y' ≤ 2 * x := by
    have hNx : (N : ℝ) ≤ x := (Nat.floor_le (by linarith)).trans hyx
    dsimp [y']; linarith
  have hy'c_le6 : y' ^ c ≤ 6 := by
    have hc_le1 : c ≤ 1 := by dsimp [c]; rw [div_le_one hlogx_pos]; linarith
    have h2c : (2 : ℝ) ^ c ≤ 2 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two hc_le1).trans_eq (Real.rpow_one 2)
    have hxc : x ^ c = Real.exp 1 := by
      dsimp [c]; rw [Real.rpow_def_of_pos hx_pos, mul_one_div_cancel hlogx_pos.ne']
    calc y' ^ c ≤ (2 * x) ^ c := Real.rpow_le_rpow hy'_pos.le hy'_le_2x hc_pos.le
      _ = (2 : ℝ) ^ c * x ^ c := Real.mul_rpow zero_le_two hx_pos.le
      _ ≤ 2 * 3 := mul_le_mul h2c (hxc ▸ Real.exp_one_lt_three.le) (by positivity) (by norm_num)
      _ = 6 := by norm_num
  have hstep_id : ∀ m ∈ Ioc M M', ∀ r ∈ Ioc U R_max,
      (if m * r ≤ N then (1 : ℂ) else 0) = TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ)) := by
    intro m hm r hr
    have hmr_pos : (0 : ℝ) < ((m * r : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (by have := (mem_Ioc.mp hm).1; omega)
        (by have := (mem_Ioc.mp hr).1; omega)
    split_ifs with hle
    · rw [TauCeti.perronStep_of_one_lt ((one_lt_div hmr_pos).mpr (by
        have h1 : ((m * r : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hle; dsimp [y']; linarith))]
    · rw [TauCeti.perronStep_of_lt_one ((div_lt_one hmr_pos).mpr (by
        have h1 : (N : ℝ) + 1 ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ m * r)
        dsimp [y']; linarith))]
  have hsum_step :
      (∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ N),
        α m * β r * χ ((m * r : ℕ) : ZMod d)) =
      ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
        α m * β r * χ ((m * r : ℕ) : ZMod d) *
          TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun r hr ↦ by rw [← hstep_id m hm r hr]; split_ifs <;> simp
  have hperron_int :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t =
      ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
        α m * β r * χ ((m * r : ℕ) : ZMod d) *
          TauCeti.truncatedPerronKernel (y' / ((m * r : ℕ) : ℝ)) c T := by
    have hfun : (fun t : ℝ ↦ A_blk t * B_blk t * TauCeti.perronIntegrand y' c t) =
        fun t ↦ ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
          (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t := by
      ext t; dsimp [A_blk, B_blk]; rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def]
      conv_rhs => rw [Complex.ofReal_div]
      rw [Complex.div_cpow_ofReal_nonneg hy'_pos.le (Nat.cast_nonneg (m * r)),
        Complex.ofReal_natCast]
      have hχ_mul : χ ((m * r : ℕ) : ZMod d) = χ (m : ZMod d) * χ (r : ZMod d) := by
        rw [Nat.cast_mul, map_mul]
      have hmr_cpow : (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
          (r : ℂ) ^ (-((c : ℂ) + t * Complex.I)) =
          (((m * r : ℕ) : ℂ) ^ ((c : ℂ) + t * Complex.I))⁻¹ := by
        rw [← Complex.cpow_neg, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast r,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg r),
          ← Complex.ofReal_mul, ← Nat.cast_mul, Complex.ofReal_natCast]
      rw [hχ_mul, div_eq_mul_inv, div_eq_mul_inv]
      calc α m * χ (m : ZMod d) *
            (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
            (β r * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))) *
            ((y' : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I)⁻¹)
          = α m * β r *
              (χ (m : ZMod d) * χ (r : ZMod d)) *
              ((y' : ℂ) ^ ((c : ℂ) + t * Complex.I) * ((c : ℂ) + t * Complex.I)⁻¹ *
                ((m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) *
                  (r : ℂ) ^ (-((c : ℂ) + t * Complex.I)))) := by ring
        _ = _ := by rw [hmr_cpow]; ring
    have hint_mr : ∀ m ∈ Ioc M M', ∀ r ∈ Ioc U R_max,
        IntervalIntegrable (fun t ↦ (α m * β r *
          χ ((m * r : ℕ) : ZMod d)) * TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t)
          MeasureTheory.volume (-T) T := fun m hm r hr ↦ by
      have hmr_ne : y' / ((m * r : ℕ) : ℝ) ≠ 0 := div_ne_zero hy'_pos.ne' (by
        exact_mod_cast (Nat.mul_pos (by have := (mem_Ioc.mp hm).1; omega)
          (by have := (mem_Ioc.mp hr).1; omega)).ne')
      exact (TauCeti.intervalIntegrable_perronIntegrand hmr_ne hc_pos.ne' _ _).const_mul _
    rw [hfun]
    have hsum_m : ∫ t in (-T)..T, ∑ m ∈ Ioc M M', (fun t ↦ ∑ r ∈ Ioc U R_max,
        (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
          TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t) t =
        ∑ m ∈ Ioc M M', ∫ t in (-T)..T, ∑ r ∈ Ioc U R_max,
          (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t := by
      refine intervalIntegral.integral_finsetSum fun m hm ↦ ?_
      have hfn : (fun t ↦ ∑ r ∈ Ioc U R_max,
          (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t) =
          ∑ r ∈ Ioc U R_max, fun t ↦
            (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
              TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t := by ext t; simp
      rw [hfn]; exact IntervalIntegrable.sum _ (hint_mr m hm)
    rw [hsum_m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hsum_r : ∫ t in (-T)..T, ∑ r ∈ Ioc U R_max, (fun t ↦
        (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
          TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t) t =
        ∑ r ∈ Ioc U R_max, ∫ t in (-T)..T,
          (α m * β r * χ ((m * r : ℕ) : ZMod d)) *
            TauCeti.perronIntegrand (y' / ((m * r : ℕ) : ℝ)) c t :=
      intervalIntegral.integral_finsetSum (hint_mr m hm)
    rw [hsum_r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [intervalIntegral.integral_const_mul, TauCeti.truncatedPerronKernel_def]; ring
  have herr_pt : ∀ m ∈ Ioc M M', ∀ r ∈ Ioc U R_max,
      ‖TauCeti.truncatedPerronKernel (y' / ((m * r : ℕ) : ℝ)) c T -
        TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ))‖ ≤ 8 / x ^ 4 := by
    intro m hm r hr
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    have hr1 : 1 ≤ r := by have := (mem_Ioc.mp hr).1; omega
    have hm_le : m ≤ 2 * M := (mem_Ioc.mp hm).2.trans hM'
    have hr_le : r ≤ R_max := (mem_Ioc.mp hr).2
    have hmr_le_2x : ((m * r : ℕ) : ℝ) ≤ 2 * x := by
      have h1 : m * r ≤ 2 * (M * R_max) := by nlinarith
      exact ((Nat.cast_le.mpr (h1.trans (by omega) : m * r ≤ 2 * ⌊x⌋₊)).trans
        (by push_cast; linarith [Nat.floor_le hx_pos.le]))
    have hmr_pos : (0 : ℝ) < ((m * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm1 hr1
    have hmr_ge1 : (1 : ℝ) ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hm1 hr1
    have hne1 : y' / ((m * r : ℕ) : ℝ) ≠ 1 := fun heq ↦ by
      have h1 : y' = ((m * r : ℕ) : ℝ) := (div_eq_one_iff_eq hmr_pos.ne').mp heq
      have h2 : (2 * N + 1 : ℕ) = 2 * (m * r) := by
        dsimp [y'] at h1
        exact_mod_cast (by push_cast at h1 ⊢; linarith :
          ((2 * N + 1 : ℕ) : ℝ) = ((2 * (m * r) : ℕ) : ℝ))
      omega
    have hlog_ge : 1 / (4 * x) ≤ |Real.log (y' / ((m * r : ℕ) : ℝ))| := by
      by_cases hkN : m * r ≤ N
      · have hlog1 := Real.one_sub_inv_le_log_of_pos (div_pos hy'_pos hmr_pos)
        rw [inv_div] at hlog1
        have hsub : 1 - ((m * r : ℕ) : ℝ) / y' = (y' - ((m * r : ℕ) : ℝ)) / y' := by field_simp
        have hy'_sub : 1 / 2 ≤ y' - ((m * r : ℕ) : ℝ) := by
          have : ((m * r : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr hkN; dsimp [y']; linarith
        exact (((by rw [div_le_div_iff₀ (by positivity) hy'_pos]; nlinarith :
          1 / (4 * x) ≤ (y' - ((m * r : ℕ) : ℝ)) / y')).trans (hsub ▸ hlog1)).trans
          (le_abs_self _)
      · have hgt : N + 1 ≤ m * r := by omega
        have hlog1 := Real.one_sub_inv_le_log_of_pos (div_pos hmr_pos hy'_pos)
        rw [inv_div] at hlog1
        have hsub : 1 - y' / ((m * r : ℕ) : ℝ) = (((m * r : ℕ) : ℝ) - y') / ((m * r : ℕ) : ℝ) := by
          field_simp
        have hk1 : (N : ℝ) + 1 ≤ ((m * r : ℕ) : ℝ) := by exact_mod_cast hgt
        have hk_sub : 1 / 2 ≤ ((m * r : ℕ) : ℝ) - y' := by dsimp [y']; linarith
        have hlog_neg : |Real.log (y' / ((m * r : ℕ) : ℝ))| =
            |Real.log (((m * r : ℕ) : ℝ) / y')| := by
          rw [Real.log_div hy'_pos.ne' hmr_pos.ne', Real.log_div hmr_pos.ne' hy'_pos.ne',
            ← neg_sub (Real.log _), abs_neg]
        rw [hlog_neg]
        exact (((by rw [div_le_div_iff₀ (by positivity) hmr_pos]; nlinarith :
          1 / (4 * x) ≤ (((m * r : ℕ) : ℝ) - y') / ((m * r : ℕ) : ℝ))).trans
          (hsub ▸ hlog1)).trans (le_abs_self _)
    have hratio_c : (y' / ((m * r : ℕ) : ℝ)) ^ c ≤ 6 := by
      rw [Real.div_rpow hy'_pos.le hmr_pos.le]
      exact (div_le_self (by positivity) (Real.one_le_rpow hmr_ge1 hc_pos.le)).trans hy'c_le6
    refine (TauCeti.norm_truncatedPerronKernel_sub_step_le (div_pos hy'_pos hmr_pos) hne1 hc_pos
      hT_pos).trans ?_
    have hpi3 : (3 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    have hT_nn : 0 ≤ T := hT_pos.le
    calc (y' / ((m * r : ℕ) : ℝ)) ^ c / (Real.pi * T * |Real.log (y' / ((m * r : ℕ) : ℝ))|)
        ≤ 6 / (3 * x ^ 5 * (1 / (4 * x))) :=
          div_le_div₀ (by positivity) hratio_c (by positivity)
            (mul_le_mul (mul_le_mul_of_nonneg_right hpi3 hT_nn)
              hlog_ge (by positivity) (by positivity))
      _ = 8 / x ^ 4 := by field_simp; ring
  have herr_sum :
      ‖(∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
          α m * β r * χ ((m * r : ℕ) : ZMod d) *
            TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ))) -
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t‖ ≤
      48 * (Real.log x) ^ 2 / x ^ 3 := by
    rw [hperron_int, ← Finset.sum_sub_distrib]
    have hsum_m : (∑ m ∈ Ioc M M', ‖α m‖) ≤ 6 * M * Real.log x := by
      have hlog4 : 1 + Real.log (2 * (2 * M : ℝ)) ≤ 3 * Real.log x := by
        have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (2 * M)))
          (by linarith : 2 * (2 * (M : ℝ)) ≤ 4 * x)
        rw [Real.log_mul (by norm_num) hx_pos.ne',
          show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog_le
        push_cast at hlog_le
        linarith [Real.log_two_lt_d9]
      calc ∑ m ∈ Ioc M M', ‖α m‖
          ≤ ∑ m ∈ Icc 1 (2 * M), (m.divisors.card : ℝ) :=
            (Finset.sum_le_sum fun m _ ↦
              (hα m).trans (abs_vaughanWeightB_le_card_divisors (U : ℝ) m)).trans
              (Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ mem_Icc.mpr
                ⟨by have := (mem_Ioc.mp hm).1; omega, (mem_Ioc.mp hm).2.trans hM'⟩)
                fun _ _ _ ↦ Nat.cast_nonneg _)
        _ ≤ (2 * M : ℝ) * (1 + Real.log (2 * (2 * M : ℝ))) := by
            have hdiv := Nat.sum_Icc_card_divisors_le (M := 2 * M) (by omega)
            push_cast at hdiv; exact hdiv
        _ ≤ (2 * M : ℝ) * (3 * Real.log x) := mul_le_mul_of_nonneg_left hlog4 (by positivity)
        _ = 6 * M * Real.log x := by ring
    have hsum_r : (∑ r ∈ Ioc U R_max, ‖β r‖) ≤ R_max * Real.log x := by
      calc ∑ r ∈ Ioc U R_max, ‖β r‖
          ≤ ∑ _r ∈ Ioc U R_max, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ hβ r
        _ = ((R_max - U : ℕ) : ℝ) := by simp
        _ ≤ R_max := Nat.cast_le.mpr (Nat.sub_le R_max U)
        _ ≤ R_max * Real.log x := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith)
    calc ‖_‖ ≤ ∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
            ‖α m‖ * ‖β r‖ * (8 / x ^ 4) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
          rw [← Finset.sum_sub_distrib]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦ ?_)
          rw [← mul_sub, norm_mul, norm_mul, norm_mul, norm_sub_rev]
          exact mul_le_mul (mul_le_of_le_one_right (by positivity) (χ.norm_le_one _))
            (herr_pt m hm r hr) (norm_nonneg _) (by positivity)
      _ = (8 / x ^ 4) * ((∑ m ∈ Ioc M M', ‖α m‖) *
            ∑ r ∈ Ioc U R_max, ‖β r‖) := by
          have hs : ∀ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
              ‖α m‖ * ‖β r‖ * (8 / x ^ 4) =
              (‖α m‖ * (8 / x ^ 4)) *
                ∑ r ∈ Ioc U R_max, ‖β r‖ := fun m _ ↦ by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [Finset.sum_congr rfl hs, ← Finset.sum_mul, ← Finset.sum_mul]; ring
      _ ≤ (8 / x ^ 4) * ((6 * M * Real.log x) * (R_max * Real.log x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hsum_m hsum_r
            (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)) (by positivity)
      _ ≤ 48 * x * (Real.log x) ^ 2 / x ^ 4 := by
          have hMRx : (M : ℝ) * R_max ≤ x := by
            have h1 : ((M * R_max : ℕ) : ℝ) ≤ x :=
              (Nat.cast_le.mpr hMR).trans (Nat.floor_le hx_pos.le)
            simpa only [Nat.cast_mul] using h1
          calc (8 / x ^ 4) * ((6 * M * Real.log x) * (R_max * Real.log x))
              = 48 * ((M : ℝ) * R_max) * (Real.log x) ^ 2 / x ^ 4 := by ring
            _ ≤ 48 * x * (Real.log x) ^ 2 / x ^ 4 := by gcongr
      _ = 48 * (Real.log x) ^ 2 / x ^ 3 := by field_simp
  have hint_bd :
      ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t‖ ≤
        ∫ t in (-T)..T, ‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
    have hcontA : Continuous A_blk := continuous_finsetSum _ fun m hm ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hm).1; omega) c)
    have hcontB : Continuous B_blk := continuous_finsetSum _ fun r hr ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hr).1; omega) c)
    have hcontN : Continuous fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀
        fun t ↦ norm_ne_zero_iff.mpr fun h ↦ hc_pos.ne' (by simpa using congr_arg Complex.re h)
    have hpt_bd : ∀ t : ℝ, ‖A_blk t * B_blk t * TauCeti.perronIntegrand y' c t‖ ≤
        6 * (‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹) := fun t ↦ by
      rw [norm_mul, norm_mul, TauCeti.norm_perronIntegrand hy'_pos c t, ← Complex.norm_add_mul_I]
      have h1 : y' ^ c / ‖(c : ℂ) + t * Complex.I‖ ≤ 6 * ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
        rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right hy'c_le6 (by positivity)
      calc ‖A_blk t‖ * ‖B_blk t‖ * (y' ^ c / ‖(c : ℂ) + t * Complex.I‖)
          ≤ ‖A_blk t‖ * ‖B_blk t‖ * (6 * ‖(c : ℂ) + t * Complex.I‖⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 6 * (‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹) := by ring
    have hbound : IntervalIntegrable
        (fun t : ℝ ↦ 6 * (‖A_blk t‖ * ‖B_blk t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹))
        MeasureTheory.volume (-T) T :=
      (((hcontA.norm.mul hcontB.norm).mul hcontN).const_mul 6).intervalIntegrable (-T) T
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le (by linarith : -T ≤ T)
      (Filter.Eventually.of_forall fun t _ ↦ hpt_bd t) hbound
    rw [intervalIntegral.integral_const_mul] at hnorm_int
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have h3pi : (2 * Real.pi)⁻¹ * 6 ≤ 1 := by
      rw [inv_mul_le_iff₀ (by positivity)]; linarith [Real.pi_gt_three]
    calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ ((2 * Real.pi)⁻¹ * 6) * ∫ t in (-T)..T, _ :=
          (mul_le_mul_of_nonneg_left hnorm_int (by positivity)).trans_eq (by ring)
      _ ≤ 1 * ∫ t in (-T)..T, _ := mul_le_mul_of_nonneg_right h3pi h_int_nn
      _ = _ := one_mul _
  rw [hsum_step]
  have htri := norm_add_le
    (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t)
    ((∑ m ∈ Ioc M M', ∑ r ∈ Ioc U R_max,
        α m * β r * χ ((m * r : ℕ) : ZMod d) *
          TauCeti.perronStep (y' / ((m * r : ℕ) : ℝ))) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (-T)..T, A_blk t * B_blk t * TauCeti.perronIntegrand y' c t)
  rw [add_sub_cancel] at htri
  exact htri.trans (add_le_add hint_bd herr_sum)

lemma typeII_l2_core_le {x Q P₀_r : ℝ} (hx : 0 ≤ x) (hP₀ : 0 < P₀_r)
    {D₁ D₂ U M R_max : ℕ} (hD₁ : 1 ≤ D₁) (hD_P₀ : P₀_r ≤ D₁) (hD_2 : D₂ ≤ 2 * D₁)
    (hD_Q : (D₂ : ℝ) ≤ Q) (hU1 : 1 ≤ U) (hM_xU : (M : ℝ) ≤ x / U)
    (hMRx : (M : ℝ) * R_max ≤ x) (hR_x : (R_max : ℝ) ≤ x / U) :
    (D₁ : ℝ)⁻¹ * Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M) *
        Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) ≤
      4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r := by
  let E : ℝ := 4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r
  have hQ_nn : 0 ≤ Q := (Nat.cast_nonneg D₂).trans hD_Q
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  have hD₁_pos : (0 : ℝ) < D₁ := by exact_mod_cast hD₁
  have h1 : Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) ≤
      Real.sqrt (((D₂ : ℝ) ^ 2 + R_max) * R_max) :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
      (by linarith [show ((R_max - U : ℕ) : ℝ) ≤ R_max from Nat.cast_le.mpr (Nat.sub_le R_max U)])
      (Nat.cast_nonneg _))
  refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans ?_
  rw [mul_assoc, ← Real.sqrt_mul (by positivity),
    ← Real.sqrt_sq (inv_nonneg.mpr hD₁_pos.le), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_iff.mpr ⟨hE_nn, ?_⟩
  have hD_rat : (D₂ : ℝ) / D₁ ≤ 2 := (div_le_iff₀ hD₁_pos).mpr (by exact_mod_cast hD_2)
  have hD_rat_sq : ((D₂ : ℝ) / D₁) ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (by positivity) hD_rat 2).trans_eq (by norm_num)
  have h_exp : ((D₁ : ℝ)⁻¹) ^ 2 * (((D₂ : ℝ) ^ 2 + M) * M * (((D₂ : ℝ) ^ 2 + R_max) * R_max)) =
      ((D₂ : ℝ) / D₁) ^ 2 * (D₂ : ℝ) ^ 2 * (M * R_max) +
      ((D₂ : ℝ) / D₁) ^ 2 * (M * R_max) * (M + R_max) +
      (M * R_max) ^ 2 / (D₁ : ℝ) ^ 2 := by field_simp; ring
  rw [h_exp]
  have ht1 : ((D₂ : ℝ) / D₁) ^ 2 * (D₂ : ℝ) ^ 2 * (M * R_max) ≤ 4 * Q ^ 2 * x :=
    (mul_le_mul (mul_le_mul hD_rat_sq (pow_le_pow_left₀ (Nat.cast_nonneg _) hD_Q 2)
      (by positivity) (by positivity)) hMRx (by positivity) (by positivity)).trans_eq (by ring)
  have ht2 : ((D₂ : ℝ) / D₁) ^ 2 * (M * R_max) * (M + R_max) ≤ 8 * x ^ 2 / U := by
    have hsum_mr : (M : ℝ) + R_max ≤ 2 * (x / U) := by linarith
    calc ((D₂ : ℝ) / D₁) ^ 2 * (M * R_max) * (M + R_max)
        ≤ (4 * x) * (2 * (x / U)) :=
          mul_le_mul (mul_le_mul hD_rat_sq hMRx (by positivity) (by positivity))
            hsum_mr (by positivity) (by positivity)
      _ = 8 * x ^ 2 / U := by ring
  have ht3 : (M * R_max) ^ 2 / (D₁ : ℝ) ^ 2 ≤ x ^ 2 / P₀_r ^ 2 := by
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hMRx 2)
      (pow_le_pow_left₀ (by positivity) (inv_anti₀ hP₀ hD_P₀) 2) (by positivity) (by positivity)
  have hE_sq : E ^ 2 = 16 * Q ^ 2 * x + 9 * x ^ 2 / U + x ^ 2 / P₀_r ^ 2 +
      24 * Q * Real.sqrt x * (x / Real.sqrt U) + 8 * Q * Real.sqrt x * (x / P₀_r) +
      6 * (x / Real.sqrt U) * (x / P₀_r) := by
    dsimp [E]
    calc (4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r) ^ 2
        = 16 * Q ^ 2 * (Real.sqrt x) ^ 2 + 9 * x ^ 2 / (Real.sqrt U) ^ 2 + x ^ 2 / P₀_r ^ 2 +
            24 * Q * Real.sqrt x * (x / Real.sqrt U) + 8 * Q * Real.sqrt x * (x / P₀_r) +
            6 * (x / Real.sqrt U) * (x / P₀_r) := by ring
      _ = _ := by rw [Real.sq_sqrt hx, Real.sq_sqrt (Nat.cast_nonneg U)]
  calc _ ≤ 4 * Q ^ 2 * x + 8 * x ^ 2 / U + x ^ 2 / P₀_r ^ 2 := add_le_add (add_le_add ht1 ht2) ht3
    _ ≤ E ^ 2 := by
        rw [hE_sq]
        have hu : 8 * x ^ 2 / (U : ℝ) ≤ 9 * x ^ 2 / (U : ℝ) := by
          have : 8 * (x ^ 2 / (U : ℝ)) ≤ 9 * (x ^ 2 / (U : ℝ)) :=
            by linarith [show 0 ≤ x ^ 2 / (U : ℝ) by positivity]
          simpa only [mul_div_assoc'] using this
        linarith [show 0 ≤ 24 * Q * Real.sqrt x * (x / Real.sqrt U) by positivity,
          show 0 ≤ 8 * Q * Real.sqrt x * (x / P₀_r) by positivity,
          show 0 ≤ 6 * (x / Real.sqrt U) * (x / P₀_r) by positivity,
          show 0 ≤ Q ^ 2 * x by positivity]

lemma sum_Ioc_alpha_sq_le {U M M' : ℕ} (hUM : U ≤ M) (hU1 : 1 ≤ U)
    (α : ℕ → ℂ) (hα : ∀ m, ‖α m‖ ≤ |vaughanWeightB (U : ℝ) m|)
    {x : ℝ} (hx : Real.exp 20 ≤ x) (hMx : (M : ℝ) ≤ x) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (∑ m ∈ Ioc M (M + M), ‖if m ≤ M' then α m *
        (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) else 0‖ ^ 2) ≤
      54 * (M : ℝ) * (Real.log x) ^ 3 := by
  have hx_pos : 0 < x := (Real.exp_pos 20).trans_le hx
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlog4 : 1 + Real.log (2 * (2 * (M : ℝ))) ≤ 3 * Real.log x := by
    have hlog_le := Real.log_le_log (by exact_mod_cast (by omega : 0 < 2 * (2 * M)))
      (by linarith : 2 * (2 * (M : ℝ)) ≤ 4 * x)
    rw [Real.log_mul (by norm_num) hx_pos.ne',
      show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog_le
    push_cast at hlog_le
    linarith [Real.log_two_lt_d9]
  have h1 : (∑ m ∈ Ioc M (M + M), ‖if m ≤ M' then α m *
      (m : ℂ) ^ (-((c : ℂ) + t * Complex.I)) else 0‖ ^ 2) ≤
      ∑ m ∈ Icc 1 (2 * M), (m.divisors.card : ℝ) ^ 2 := by
    refine (Finset.sum_le_sum fun m hm ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun m hm ↦ mem_Icc.mpr ⟨by have := (mem_Ioc.mp hm).1; omega,
        by have := (mem_Ioc.mp hm).2; omega⟩) fun _ _ _ ↦ sq_nonneg _)
    have hm1 : 1 ≤ m := by have := (mem_Ioc.mp hm).1; omega
    split_ifs
    · rw [norm_mul]
      exact pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_right (norm_nonneg _)
        (norm_natCast_cpow_neg_line_le_one hm1 hc t)).trans
        ((hα m).trans (abs_vaughanWeightB_le_card_divisors (U : ℝ) m))) 2
    · simp
  have h2 := Nat.sum_Icc_card_divisors_sq_le_two_mul (M := 2 * M) (by omega)
  have h3 : ((2 * M : ℕ) : ℝ) * (1 + Real.log (2 * ((2 * M : ℕ) : ℝ))) ^ 3 ≤
      (2 * (M : ℝ)) * (3 * Real.log x) ^ 3 := by
    have hlog_nn : 0 ≤ Real.log (2 * (2 * (M : ℝ))) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * (2 * M)))
    push_cast
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hlog4 3) (by positivity)
  exact (h1.trans h2).trans (h3.trans_eq (by ring))

lemma sum_Ioc_beta_sq_le {U R_max : ℕ} (β : ℕ → ℂ) (hβ : ∀ r, ‖β r‖ ≤ 1)
    {x : ℝ} (hx : Real.exp 20 ≤ x) {c : ℝ} (hc : 0 ≤ c) (t : ℝ) :
    (∑ r ∈ Ioc U R_max,
      ‖β r * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ^ 2) ≤
      (R_max : ℝ) * (Real.log x) ^ 2 := by
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have h1 : (∑ r ∈ Ioc U R_max,
      ‖β r * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ^ 2) ≤ ∑ _r ∈ Ioc U R_max, (1 : ℝ) :=
    Finset.sum_le_sum fun r hr ↦ by
      have hr1 : 1 ≤ r := by have := (mem_Ioc.mp hr).1; omega
      rw [norm_mul]
      have hb : ‖β r‖ * ‖(r : ℂ) ^ (-((c : ℂ) + t * Complex.I))‖ ≤ 1 :=
        (mul_le_mul (hβ r) (norm_natCast_cpow_neg_line_le_one hr1 hc t) (norm_nonneg _)
          zero_le_one).trans_eq (one_mul 1)
      exact (pow_le_one₀ (by positivity) hb)
  have h2 : (∑ _r ∈ Ioc U R_max, (1 : ℝ)) ≤ R_max := by
    simp only [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Nat.sub_le R_max U)
  have h3 : (R_max : ℝ) ≤ R_max * (Real.log x) ^ 2 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) (by nlinarith)
  exact h1.trans (h2.trans h3)

/-- Dyadic modulus-shell Type II large-sieve estimate on $(D_1, D_2] \subseteq [P_0, Q]$
uniformly over $y \in [2, x]$. -/
theorem sum_dyadic_shell_typeII_le {x Q P₀_r : ℝ} (hx : Real.exp 20 ≤ x)
    (hP₀_r : 1 ≤ P₀_r) {D₁ D₂ : ℕ} (hD₁ : 1 ≤ D₁) (hD_le : D₁ ≤ D₂)
    (hD_P₀ : P₀_r ≤ D₁) (hD_2 : D₂ ≤ 2 * D₁) (hD_Q : (D₂ : ℝ) ≤ Q)
    {U M M' R_max : ℕ} (hU1 : 1 ≤ U) (hUM : U ≤ M) (hM' : M' ≤ 2 * M)
    (hM'_x : (M' : ℝ) ≤ x / U) (hMR : M * R_max ≤ ⌊x⌋₊) (hR_x : (R_max : ℝ) ≤ x / U)
    (α β : ℕ → ℂ) (hα : ∀ m, ‖α m‖ ≤ |vaughanWeightB (U : ℝ) m|) (hβ : ∀ r, ‖β r‖ ≤ 1) :
    (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive,
          sSup ((fun y ↦
            ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
              α m * β r *
                χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)) ≤
      416 * (Real.log x) ^ 4 * (4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r) +
        ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by
  have hx2 : 2 ≤ x := two_le_exp_twenty.trans hx
  have hx_pos : 0 < x := by linarith
  have hlogx_ge20 : 20 ≤ Real.log x := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 20) hx
  have hlogx_pos : 0 < Real.log x := by linarith
  let E : ℝ := 4 * Q * Real.sqrt x + 3 * x / Real.sqrt U + x / P₀_r
  have hQ_pos : 0 < Q := ((by exact_mod_cast hD₁ : (0 : ℝ) < D₁).trans_le
    (Nat.cast_le.mpr hD_le)).trans_le hD_Q
  have hE_nn : 0 ≤ E := by dsimp [E]; positivity
  by_cases h_empty : R_max = 0 ∨ M' ≤ M
  · have hzero : ∀ d ∈ Finset.Ioc D₁ D₂,
        ∀ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
          DirichletCharacter.IsPrimitive,
        sSup ((fun y ↦ ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          α m * β r *
            χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x) = 0 := fun d _ χ _ ↦ by
      have hconst : (fun y ↦ ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          α m * β r *
            χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x = {0} := by
        ext z; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
        rcases h_empty with rfl | hMM'
        · constructor
          · rintro ⟨_, _, rfl⟩; simp
          · rintro rfl; exact ⟨2, ⟨le_rfl, hx2⟩, by simp⟩
        · constructor
          · rintro ⟨_, _, rfl⟩; simp [Ioc_eq_empty (not_lt.mpr hMM')]
          · rintro rfl; exact ⟨2, ⟨le_rfl, hx2⟩, by simp [Ioc_eq_empty (not_lt.mpr hMM')]⟩
      rw [hconst, csSup_singleton]
    rw [Finset.sum_eq_zero fun d hd ↦ by
      rw [Finset.sum_eq_zero fun χ hχ ↦ hzero d hd χ hχ, mul_zero]]
    positivity
  push Not at h_empty
  rcases h_empty with ⟨hR0, hMM'⟩
  have hR1 : 1 ≤ R_max := Nat.pos_of_ne_zero hR0
  have hM_xU : (M : ℝ) ≤ x / U := (Nat.cast_le.mpr hMM'.le).trans hM'_x
  let c : ℝ := 1 / Real.log x
  let T : ℝ := x ^ 5
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_le_T : c ≤ T := by
    have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_one hlogx_pos]; linarith
    exact hc1.trans (one_le_pow₀ (by linarith))
  let A_blk (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ := ∑ m ∈ Ioc M M',
    α m * χ (m : ZMod d) * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  let B_blk (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) : ℂ := ∑ r ∈ Ioc U R_max,
    β r * χ (r : ZMod d) * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
  let f_int (d : ℕ) (χ : DirichletCharacter ℂ d) (t : ℝ) : ℝ :=
    ‖A_blk d χ t‖ * ‖B_blk d χ t‖ * ‖(c : ℂ) + t * Complex.I‖⁻¹
  have hcontN : Continuous fun t : ℝ ↦ ‖(c : ℂ) + t * Complex.I‖⁻¹ :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).norm.inv₀
      fun t ↦ norm_ne_zero_iff.mpr fun h ↦ hc_pos.ne' (by simpa using congr_arg Complex.re h)
  have hf_int_able : ∀ d : ℕ, ∀ χ : DirichletCharacter ℂ d,
      IntervalIntegrable (f_int d χ) MeasureTheory.volume (-T) T := fun d χ ↦ by
    have hcontA : Continuous (A_blk d χ) := continuous_finsetSum _ fun m hm ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hm).1; omega) c)
    have hcontB : Continuous (B_blk d χ) := continuous_finsetSum _ fun r hr ↦
      continuous_const.mul (continuous_cpow_neg_line (by have := (mem_Ioc.mp hr).1; omega) c)
    exact ((hcontA.norm.mul hcontB.norm).mul hcontN).intervalIntegrable (-T) T
  have hsSup_le : ∀ d : ℕ, ∀ χ : DirichletCharacter ℂ d,
      sSup ((fun y ↦
        ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
          α m * β r *
            χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x) ≤
      (∫ t in (-T)..T, f_int d χ t) + 48 * (Real.log x) ^ 2 / x ^ 3 := fun d χ ↦ by
    refine csSup_le ((Set.nonempty_Icc.mpr hx2).image _) ?_
    rintro _ ⟨y, ⟨hy2, hyx⟩, rfl⟩
    exact norm_typeII_block_le_perron hx hU1 hUM hM' hMR α β hα hβ χ hy2 hyx
  have hsum_step1 :
      (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            sSup ((fun y ↦
              ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
                α m * β r *
                  χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)) ≤
      (∫ t in (-T)..T,
        (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
          ‖(c : ℂ) + t * Complex.I‖⁻¹) +
        ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by
    have h1 :
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, sSup ((fun y ↦
                ‖∑ m ∈ Ioc M M', ∑ r ∈ (Ioc U R_max).filter (fun r ↦ m * r ≤ ⌊y⌋₊),
                  α m * β r *
                    χ ((m * r : ℕ) : ZMod d)‖) '' Set.Icc 2 x)) ≤
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t) +
        ∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, (48 * (Real.log x) ^ 2 / x ^ 3) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun d _ ↦ ?_
      rw [← mul_add, ← Finset.sum_add_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun χ _ ↦ hsSup_le d χ) (by positivity)
    have herr :
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, (48 * (Real.log x) ^ 2 / x ^ 3)) ≤
          ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by
      calc ∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
            ∑ _χ ∈ _, (48 * (Real.log x) ^ 2 / x ^ 3)
          ≤ ∑ _d ∈ Finset.Ioc D₁ D₂, (48 * (Real.log x) ^ 2 / x ^ 3) :=
            Finset.sum_le_sum fun d hd ↦ by
            rw [sum_const, nsmul_eq_mul, ← mul_assoc]
            exact (mul_le_mul_of_nonneg_right
              (Chebyshev.inv_totient_mul_card_primitive_le_one (by have := (mem_Ioc.mp hd).1; omega))
              (by positivity)).trans_eq (one_mul _)
        _ = ((D₂ - D₁ : ℕ) : ℝ) * (48 * (Real.log x) ^ 2 / x ^ 3) := by simp [Nat.card_Ioc]
    have hsub_sum :
        (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t) ≤
        ∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.Ioc_subset_Icc_self fun d _ _ ↦
        mul_nonneg (by positivity) (Finset.sum_nonneg fun χ _ ↦
          intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ by dsimp [f_int]; positivity)
    have hpull : ∀ d ∈ Finset.Icc D₁ D₂,
        (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t =
        ∫ t in (-T)..T, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, f_int d χ t := fun d _ ↦ by
      rw [← intervalIntegral.integral_finsetSum (fun χ _ ↦ hf_int_able d χ),
        ← intervalIntegral.integral_const_mul]
    have hswap : (∑ d ∈ Finset.Ioc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ∫ t in (-T)..T, f_int d χ t) ≤
        ∫ t in (-T)..T, (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
          ‖(c : ℂ) + t * Complex.I‖⁻¹ := by
      refine hsub_sum.trans_eq ?_
      have hint_d : ∫ t in (-T)..T, ∑ d ∈ Finset.Icc D₁ D₂, (fun t ↦ (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, f_int d χ t) t =
          ∑ d ∈ Finset.Icc D₁ D₂, ∫ t in (-T)..T, (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive, f_int d χ t := by
        refine intervalIntegral.integral_finsetSum fun d _ ↦ ?_
        have hfn : (fun t ↦ (d.totient : ℝ)⁻¹ *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, f_int d χ t) = fun t ↦ (d.totient : ℝ)⁻¹ *
              (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
                DirichletCharacter.IsPrimitive, fun t ↦ f_int d χ t) t := by ext t; simp
        rw [hfn]
        exact (IntervalIntegrable.sum _ fun χ _ ↦ hf_int_able d χ).const_mul _
      rw [Finset.sum_congr rfl hpull, ← hint_d]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ ↦ ?_
      dsimp [f_int]; rw [← Finset.sum_mul, mul_assoc]
    exact h1.trans (add_le_add hswap herr)
  have hMRx : (M : ℝ) * R_max ≤ x := by
    have h1 : ((M * R_max : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hMR).trans (Nat.floor_le hx_pos.le)
    simpa only [Nat.cast_mul] using h1
  have hM_le_x : (M : ℝ) ≤ x :=
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_right M hR1).trans hMR)).trans (Nat.floor_le hx_pos.le)
  have h_pt_t : ∀ t : ℝ,
      (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) ≤
        32 * (Real.log x) ^ 3 * E := fun t ↦ by
    let a_t : ℕ → ℂ := fun m ↦
      if m ≤ M' then α m * (m : ℂ) ^ (-((c : ℂ) + t * Complex.I))
      else 0
    let b_t : ℕ → ℂ := fun r ↦ β r * (r : ℂ) ^ (-((c : ℂ) + t * Complex.I))
    have h_eq : ∀ d ∈ Finset.Icc D₁ D₂, ∀ χ : DirichletCharacter ℂ d,
        ‖A_blk d χ t‖ * ‖B_blk d χ t‖ =
          ‖∑ m ∈ Ioc M (M + M), ∑ r ∈ Ioc U R_max,
            a_t m * b_t r * χ ((m * r : ℕ) : ZMod d)‖ := fun d _ χ ↦ by
      have hA_eq : A_blk d χ t = ∑ m ∈ Ioc M (M + M), a_t m * χ (m : ZMod d) := by
        have hdom : Ioc M M' = (Ioc M (M + M)).filter (· ≤ M') := by
          ext m; simp only [mem_Ioc, mem_filter]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans (by omega)⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ ↦ ⟨h1, h2⟩⟩
        dsimp [A_blk]
        rw [hdom, Finset.sum_filter]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp [a_t]; split_ifs <;> [ring; simp]
      have hB_eq : B_blk d χ t = ∑ r ∈ Ioc U R_max, b_t r * χ (r : ZMod d) :=
        Finset.sum_congr rfl fun _ _ ↦ by dsimp [b_t]; ring
      rw [hA_eq, hB_eq, ← norm_mul, Finset.sum_mul_sum]
      refine congr_arg norm (Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_)
      rw [Nat.cast_mul, map_mul]; ring
    have hlhs_eq :
        (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) =
        ∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Ioc M (M + M), ∑ r ∈ Ioc U R_max,
              a_t m * b_t r * χ ((m * r : ℕ) : ZMod d)‖ :=
      Finset.sum_congr rfl fun d hd ↦ congr_arg _ (Finset.sum_congr rfl fun χ _ ↦ h_eq d hd χ)
    rw [hlhs_eq]
    have ha_l2 : (∑ m ∈ Ioc M (M + M), ‖a_t m‖ ^ 2) ≤ 54 * (M : ℝ) * (Real.log x) ^ 3 :=
      sum_Ioc_alpha_sq_le hUM hU1 α hα hx hM_le_x hc_pos.le t
    have hRx : (R_max : ℝ) ≤ x :=
      (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left R_max (by omega : 0 < M)).trans hMR)).trans
        (Nat.floor_le hx_pos.le)
    have hb_l2 : (∑ r ∈ Ioc U R_max, ‖b_t r‖ ^ 2) ≤ (R_max : ℝ) * (Real.log x) ^ 2 :=
      sum_Ioc_beta_sq_le β hβ hx hc_pos.le t
    have hlog_fac : Real.sqrt (54 * (Real.log x) ^ 3) * Real.sqrt ((Real.log x) ^ 2) ≤
        8 * (Real.log x) ^ 3 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h56 : 54 * (Real.log x) ^ 3 * (Real.log x) ^ 2 ≤ (8 * (Real.log x) ^ 3) ^ 2 := by
        have h1 : (Real.log x) ^ 5 ≤ (Real.log x) ^ 6 :=
          pow_le_pow_right₀ (by linarith) (by decide)
        nlinarith [pow_nonneg hlogx_pos.le 5]
      exact (Real.sqrt_le_sqrt h56).trans_eq (Real.sqrt_sq (by positivity))
    have hE_core := typeII_l2_core_le hx_pos.le (by linarith) hD₁ hD_P₀ hD_2 hD_Q hU1 hM_xU
      hMRx hR_x
    have hsqrt_a : Real.sqrt (((D₂ : ℝ) ^ 2 + M) * ∑ m ∈ Ioc M (M + M), ‖a_t m‖ ^ 2) ≤
        Real.sqrt (54 * (Real.log x) ^ 3) * Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha_l2 (by positivity))).trans_eq (by
        rw [show ((D₂ : ℝ) ^ 2 + M) * (54 * M * (Real.log x) ^ 3) =
          (54 * (Real.log x) ^ 3) * (((D₂ : ℝ) ^ 2 + M) * M) by ring,
          Real.sqrt_mul (by positivity)])
    have hsqrt_b : Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) *
          ∑ r ∈ Ioc U R_max, ‖b_t r‖ ^ 2) ≤
        Real.sqrt ((Real.log x) ^ 2) * Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) :=
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hb_l2 (by positivity))).trans_eq (by
        rw [show ((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * (R_max * (Real.log x) ^ 2) =
          (Real.log x) ^ 2 * (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max) by ring,
          Real.sqrt_mul (by positivity)])
    refine (LargeSieve.rectBilinear_largeSieve_le hD₁ hD_le M M U R_max a_t b_t).trans ?_
    calc (4 / (D₁ : ℝ)) * Real.sqrt _ * Real.sqrt _
        ≤ (4 / (D₁ : ℝ)) * (Real.sqrt (54 * (Real.log x) ^ 3) *
              Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M)) *
            (Real.sqrt ((Real.log x) ^ 2) *
              Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_a (by positivity)) hsqrt_b
            (Real.sqrt_nonneg _) (by positivity)
      _ = 4 * (Real.sqrt (54 * (Real.log x) ^ 3) * Real.sqrt ((Real.log x) ^ 2)) *
            ((D₁ : ℝ)⁻¹ * Real.sqrt (((D₂ : ℝ) ^ 2 + M) * M) *
              Real.sqrt (((D₂ : ℝ) ^ 2 + (R_max - U : ℕ)) * R_max)) := by ring
      _ ≤ 4 * (8 * (Real.log x) ^ 3) * E :=
          mul_le_mul (mul_le_mul_of_nonneg_left hlog_fac (by positivity)) hE_core
            (by positivity) (by positivity)
      _ = 32 * (Real.log x) ^ 3 * E := by ring
  have hint_t : ∫ t in (-T)..T, ‖(c : ℂ) + t * Complex.I‖⁻¹ ≤ 13 * Real.log x := by
    refine (Chebyshev.integral_inv_norm_ofReal_add_mul_I_le hc_pos hc_le_T).trans ?_
    have hTc : T / c = x ^ 5 * Real.log x := by dsimp [T, c]; field_simp
    have hlog_log : Real.log (Real.log x) ≤ Real.log x :=
      (Real.log_le_sub_one_of_pos hlogx_pos).trans (by linarith)
    rw [hTc, Real.log_mul (by positivity) hlogx_pos.ne', Real.log_pow]
    push_cast; linarith
  have hint_able_lhs : IntervalIntegrable
      (fun t : ℝ ↦ (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
        ‖(c : ℂ) + t * Complex.I‖⁻¹) MeasureTheory.volume (-T) T := by
    have h1 : Continuous fun t : ℝ ↦
        ∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
              DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖ :=
      continuous_finsetSum _ fun d _ ↦ continuous_const.mul (continuous_finsetSum _ fun χ _ ↦
        (continuous_finsetSum _ fun m hm ↦ continuous_const.mul
          (continuous_cpow_neg_line (by have := (mem_Ioc.mp hm).1; omega) c)).norm.mul
        (continuous_finsetSum _ fun r hr ↦ continuous_const.mul
          (continuous_cpow_neg_line (by have := (mem_Ioc.mp hr).1; omega) c)).norm)
    exact (h1.mul hcontN).intervalIntegrable (-T) T
  have hint_mono := intervalIntegral.integral_mono_on (by linarith : -T ≤ T) hint_able_lhs
    ((hcontN.intervalIntegrable (-T) T).const_mul (32 * (Real.log x) ^ 3 * E)) fun t _ ↦
      mul_le_mul_of_nonneg_right (h_pt_t t) (by positivity)
  rw [intervalIntegral.integral_const_mul] at hint_mono
  have hmain : (∫ t in (-T)..T,
      (∑ d ∈ Finset.Icc D₁ D₂, (d.totient : ℝ)⁻¹ *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).filter
            DirichletCharacter.IsPrimitive, ‖A_blk d χ t‖ * ‖B_blk d χ t‖) *
        ‖(c : ℂ) + t * Complex.I‖⁻¹) ≤ 416 * (Real.log x) ^ 4 * E :=
    hint_mono.trans ((mul_le_mul_of_nonneg_left hint_t (by positivity)).trans_eq (by ring))
  exact hsum_step1.trans (add_le_add hmain le_rfl)
end BVMu

#print axioms BVMu.norm_typeII_block_le_perron
#print axioms BVMu.sum_dyadic_shell_typeII_le
