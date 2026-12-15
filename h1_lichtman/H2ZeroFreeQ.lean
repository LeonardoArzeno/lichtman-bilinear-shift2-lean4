/-
# Etapa 2.3: o argumento 3-4-1 com Blaschke para módulo q geral   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "contine com a etapa 2" (rota de Vinogradov–Korobov). Núcleo da região livre de
  zeros: dados um raio R, um deslocamento η, uma cota M ≥ 2 e cotas de L na bola, nenhum zero de
  L(s, χ) tem 1 − Re s ≤ η/13.

ORIGEM DO CÓDIGO
  `zero_free_of_params_q` é a adaptação de `zero_free_primitive_of_params`
  (PaperLib/NumberTheory/LFunctions/DirichletZeroFree.lean, google-deepmind/formal-papers, commit
  73c76b4, licença Apache-2.0) de módulo p^γ para módulo q qualquer:
  * χ ≠ 1 é hipótese (antes vinha da primitividade em p^γ);
  * para χ² ≠ 1 o lema de Blaschke da PaperLib é aplicado ao próprio χ² (que não precisa ser
    primitivo), com a cota de L(s, χ²) na bola;
  * para χ² = 1 entra `neg_re_logDeriv_trivChar_le` (abaixo) no lugar do lema de potência de primo;
  * a correção log p/(p − 1) vira Σ_{p | q} log p/(p − 1).
  `fator_euler` repete passos de `neg_re_logDeriv_sq_eq_one_le` (PaperLib, DirichletBlaschke).

DEFINIÇÕES
  * nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `fator_euler` : p primo, Re s > 1 ⟹ 1 − p^{−s} ≠ 0, derivável, |logDeriv(1 − p^{−z})(s)| ≤
                    log p/(p − 1).
  * `neg_re_logDeriv_trivChar_le` : Re s > 1 ⟹
                    −Re L'/L(s, 1 mod q) ≤ −Re ζ'/ζ(s) + Σ_{p | q} log p/(p − 1).
  * `DirichletCharacter.zero_free_of_params_q` : χ ≠ 1 mod q, 16 ≤ H, 0 < R ≤ 1/16, 0 < η ≤ R/8,
        M = (2C_R/η)(4H)^{B R^{3/2}} log(4H) ≥ 2, 3C₀ + Σ_{p|q} log p/(p − 1) ≤ K₀,
        K₀ + 40 log M/R ≤ 1/(4η), −Re ζ'/ζ(σ) ≤ 1/(σ − 1) + C₀ em (1, 2], cotas
        |L| ≤ C_R (4H)^{B R^{3/2}} log(4H) nas bolas de raio R em 1 + η + i Im s (χ) e
        1 + η + 2i Im s (χ² se χ² ≠ 1; ζ se |Im s| ≥ 1), e (χ² ≠ 1 ou |Im s| ≥ 1)
        ⟹ L(s, χ) ≠ 0 sempre que 1 − Re s ≤ η/13.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * as cotas na bola vêm da cota de Richert (H2Richert com H2Blocos; para ζ, da PaperLib); ver a
    montagem da região em H2RegiaoQ.
-/
import H2Blocos
import PaperLib.NumberTheory.LFunctions.DirichletBlaschke
import Mathlib.Tactic

open Complex Filter Topology Finset Metric
open scoped Real

namespace H1Lichtman

/-- O fator de Euler `1 − p^{−z}` em Re s > 1: não se anula, é derivável, e
`‖logDeriv(1 − p^{−z})(s)‖ ≤ log p/(p − 1)` (passos de `neg_re_logDeriv_sq_eq_one_le`, PaperLib). -/
theorem fator_euler {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 1 < s.re) :
    (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 ∧ DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s ∧
      ‖logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖ ≤ Real.log p / ((p : ℝ) - 1) := by
  have hp_gt1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hpow_norm : ‖(p : ℂ) ^ (-s)‖ ≤ 1 / (p : ℝ) := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, neg_re,
      Real.rpow_neg hp_pos.le, one_div]
    refine inv_anti₀ hp_pos ?_
    calc (p : ℝ) = (p : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (p : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le hp_gt1.le hs.le
  have hfac_norm : 1 - 1 / (p : ℝ) ≤ ‖1 - (p : ℂ) ^ (-s)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((p : ℂ) ^ (-s))
    rw [norm_one] at htri
    linarith
  have hfac_ne : (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hfac_norm
    have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
    linarith
  have hhd : HasDerivAt (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z))
      ((p : ℂ) ^ (-s) * Complex.log (p : ℂ)) s := by
    have h1 : HasDerivAt (fun z : ℂ ↦ (p : ℂ) ^ (-z))
        ((p : ℂ) ^ (-s) * Complex.log (p : ℂ) * (-1)) s := by
      have hp_ne : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      exact (hasDerivAt_id s).neg.const_cpow (Or.inl hp_ne)
    simpa only [mul_neg, mul_one, neg_neg] using h1.const_sub (1 : ℂ)
  have hld_fac : logDeriv (fun z : ℂ ↦ 1 - (p : ℂ) ^ (-z)) s =
      (p : ℂ) ^ (-s) * Complex.log (p : ℂ) / (1 - (p : ℂ) ^ (-s)) := by
    rw [logDeriv_apply, hhd.deriv]
  refine ⟨hfac_ne, hhd.differentiableAt, ?_⟩
  rw [hld_fac, norm_div, norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hp_gt1.le)]
  have hnum : ‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p ≤ (1 / (p : ℝ)) * Real.log p :=
    mul_le_mul_of_nonneg_right (by simpa only [Complex.ofReal_natCast] using hpow_norm)
      (Real.log_nonneg hp_gt1.le)
  have hden_pos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one hp_pos).mpr hp_gt1
    linarith
  calc ‖((p : ℝ) : ℂ) ^ (-s)‖ * Real.log p / ‖1 - ((p : ℝ) : ℂ) ^ (-s)‖
      ≤ (1 / (p : ℝ)) * Real.log p / (1 - 1 / (p : ℝ)) :=
        div_le_div₀ (by positivity) hnum hden_pos
          (by simpa only [Complex.ofReal_natCast] using hfac_norm)
    _ = Real.log p / ((p : ℝ) - 1) := by
        have hp_sub : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hp_sub]

/-- **O caráter principal mod q contra ζ**: para Re s > 1,
`−Re L'/L(s, 1 mod q) ≤ −Re ζ'/ζ(s) + Σ_{p | q} log p/(p − 1)`. -/
theorem neg_re_logDeriv_trivChar_le {q : ℕ} [NeZero q] {s : ℂ} (hs : 1 < s.re) :
    -(logDeriv (1 : DirichletCharacter ℂ q).LFunction s).re ≤
      -(logDeriv riemannZeta s).re + ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) := by
  have hs1 : s ≠ 1 := fun h => by simp [h] at hs
  have heq : (1 : DirichletCharacter ℂ q).LFunction =ᶠ[𝓝 s]
      fun z : ℂ => (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z := by
    filter_upwards [(isOpen_compl_singleton (x := (1 : ℂ))).mem_nhds hs1] with z hz
    exact DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hz
  have hld_eq : logDeriv (1 : DirichletCharacter ℂ q).LFunction s =
      logDeriv (fun z : ℂ => (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, heq.deriv_eq, heq.eq_of_nhds]
  have hfac : ∀ p ∈ q.primeFactors, (1 : ℂ) - (p : ℂ) ^ (-s) ≠ 0 ∧
      DifferentiableAt ℂ (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s ∧
      ‖logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s‖ ≤ Real.log p / ((p : ℝ) - 1) :=
    fun p hp => fator_euler (Nat.prime_of_mem_primeFactors hp) hs
  set P : ℂ → ℂ := fun z => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z)) with hP
  have hPne : P s ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hfac p hp).1)
  have hPd : DifferentiableAt ℂ P s :=
    DifferentiableAt.fun_finsetProd (fun p hp => (hfac p hp).2.1)
  have hζne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  have hmul := logDeriv_mul s hPne hζne hPd (differentiableAt_riemannZeta hs1)
  have hprod : logDeriv P s = ∑ p ∈ q.primeFactors, logDeriv (fun z : ℂ => 1 - (p : ℂ) ^ (-z)) s :=
    logDeriv_fun_prod (fun p hp => (hfac p hp).1) (fun p hp => (hfac p hp).2.1)
  have hbound : ‖logDeriv P s‖ ≤ ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) := by
    rw [hprod]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => (hfac p hp).2.2)
  have hre : -(logDeriv P s).re ≤ ‖logDeriv P s‖ := by
    calc -(logDeriv P s).re = (-logDeriv P s).re := (neg_re _).symm
      _ ≤ ‖-logDeriv P s‖ := Complex.re_le_norm _
      _ = ‖logDeriv P s‖ := norm_neg _
  have hfn : (fun z : ℂ => (∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-z))) * riemannZeta z) =
      P * riemannZeta := rfl
  rw [hld_eq, hfn, hmul, add_re]
  linarith

end H1Lichtman


namespace DirichletCharacter

/-- Given explicit disk radius `R`, shift `η`, bound `M ≥ 2`, and ball bounds for `χ` and
`χ ^ 2` (or `riemannZeta` when `χ ^ 2 = 1`), any zero `s` of `χ.LFunction` satisfies
`1 - s.re > (1 / 13) * η`. -/
theorem zero_free_of_params_q {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ_ne1 : χ ≠ 1)
    {C₀ K₀ C_R B H R η M : ℝ} {s : ℂ}
    (hCR1 : 1 ≤ C_R) (hH16 : 16 ≤ H)
    (hR_pos : 0 < R) (hR_16 : R ≤ 1 / 16)
    (hη_pos : 0 < η) (hη_le_R8 : η ≤ R / 8) (hM_ge2 : 2 ≤ M)
    (hM_eq : M = (2 * C_R / η) * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hK₀_ge : 3 * C₀ + ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) ≤ K₀)
    (hkey : K₀ + 40 * Real.log M / R ≤ 1 / (4 * η))
    (hpole : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → -(logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + C₀)
    (hball1 : ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + (s.im : ℂ) * I) R,
        ‖χ.LFunction z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hball2 : χ ^ 2 ≠ 1 → ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * I) R,
        ‖(χ ^ 2).LFunction z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hball_ζ : 1 ≤ |s.im| →
      ∀ z ∈ closedBall (((1 + η : ℝ) : ℂ) + ((2 * s.im : ℝ) : ℂ) * I) R,
        ‖riemannZeta z‖ ≤ C_R * (4 * H) ^ (B * R ^ (3 / 2 : ℝ)) * Real.log (4 * H))
    (hcase : χ ^ 2 ≠ 1 ∨ 1 ≤ |s.im|) (h1mβ_le : 1 - s.re ≤ (1 / 13 : ℝ) * η) :
    χ.LFunction s ≠ 0 := by
  intro hL0
  by_cases hs_ge1 : 1 ≤ s.re
  · exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ_ne1) hs_ge1 hL0
  push Not at hs_ge1
  have hη_half : η ≤ 1 / 2 := by linarith
  set β : ℝ := s.re
  set t : ℝ := s.im
  set s₁ : ℂ := ((1 + η : ℝ) : ℂ) + (t : ℂ) * I
  set s₂ : ℂ := ((1 + η : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * I
  have hs₁_re : s₁.re = 1 + η := by simp [s₁]
  have hs₂_re : s₂.re = 1 + η := by simp [s₂]
  have hbd1 := neg_re_logDeriv_LFunction_le_of_ball_bound hχ_ne1 (s₀ := s₁)
    (by linarith) hR_pos hM_ge2 (by
      rw [hM_eq]
      exact richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₁_re
        (inv_norm_LFunction_le χ (by linarith))
        (hball1))
  have hs₁_sub : s₁ - s = ((1 + η - β : ℝ) : ℂ) := by apply Complex.ext <;> simp [s₁, β, t]
  have hdist_s : ‖s₁ - s‖ = 1 + η - β := by
    rw [hs₁_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by linarith only [hη_pos, hs_ge1])]
  have hs_mem : s ∈ dirichletZerosInClosedBall χ s₁ (R / 2) := by
    refine (mem_dirichletZerosInClosedBall hχ_ne1).mpr ⟨?_, hL0⟩
    rw [mem_closedBall, dist_eq_norm, norm_sub_rev, hdist_s]
    linarith only [h1mβ_le, hη_le_R8, hη_pos]
  have hterm_s : 15 / (16 * (1 + η - β)) ≤
      (dirichletZeroOrder χ s : ℝ) *
        ((1 + η - s.re) / ‖s₁ - s‖ ^ 2 - (1 + η - s.re) / R ^ 2) := by
    have hord : (1 : ℝ) ≤ dirichletZeroOrder χ s := by
      exact_mod_cast dirichletZeroOrder_pos_of_eq_zero hχ_ne1 hL0
    rw [hdist_s]
    have hx_pos : 0 < 1 + η - β := by linarith only [hη_pos, hs_ge1]
    have hx_le : 1 + η - β ≤ R / 4 := by linarith only [h1mβ_le, hη_le_R8, hη_pos]
    have h1 : 15 / (16 * (1 + η - β)) ≤
        (1 + η - β) / (1 + η - β) ^ 2 - (1 + η - β) / R ^ 2 := by
      have hsq : 16 * (1 + η - β) ^ 2 ≤ R ^ 2 := by nlinarith
      have hdiv : (1 + η - β) / R ^ 2 ≤ 1 / (16 * (1 + η - β)) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hR_pos) (by linarith only [hx_pos])]; linarith
      have hsimp : (1 + η - β) / (1 + η - β) ^ 2 = 1 / (1 + η - β) := by
        rw [sq]; field_simp [hx_pos.ne']
      rw [hsimp]
      have hdiff : 1 / (1 + η - β) - 1 / (16 * (1 + η - β)) = 15 / (16 * (1 + η - β)) := by
        field_simp [hx_pos.ne']; ring
      linarith only [hdiv, hdiff]
    exact h1.trans (le_mul_of_one_le_left
      ((div_nonneg (by norm_num) (by linarith only [hx_pos])).trans h1) hord)
  have hsingle : 15 / (16 * (1 + η - β)) ≤
      ∑ r ∈ dirichletZerosInClosedBall χ s₁ (R / 2),
        (dirichletZeroOrder χ r : ℝ) *
          ((1 + η - r.re) / ‖s₁ - r‖ ^ 2 - (1 + η - r.re) / R ^ 2) :=
    hterm_s.trans (single_le_sum (fun r hr ↦ dirichlet_blaschke_term_nonneg hχ_ne1 hη_pos hR_pos hr)
      hs_mem)
  rw [hs₁_re] at hbd1
  have h1_bd : -(logDeriv χ.LFunction s₁).re ≤
      8 * Real.log M / R - 15 / (16 * (1 + η - β)) := by linarith only [hbd1, hsingle]
  have hsoma_nn : 0 ≤ ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) := by
    refine Finset.sum_nonneg fun p hp => ?_
    have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact div_nonneg (Real.log_nonneg hp1.le) (by linarith)
  have h2_bd : -(logDeriv (χ ^ 2).LFunction s₂).re ≤
      8 * Real.log M / R + ∑ p ∈ q.primeFactors, Real.log p / ((p : ℝ) - 1) := by
    by_cases hsq : χ ^ 2 = 1
    · have him1 : 1 ≤ |t| := hcase.resolve_left (not_not.mpr hsq)
      have hs₂_im : 1 ≤ |s₂.im| := by
        have : s₂.im = 2 * t := by simp [s₂]
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hbdζ := neg_re_logDeriv_riemannZeta_le_of_ball_bound (s₀ := s₂) (by linarith) hs₂_im
        hR_pos (by linarith) hM_ge2 (by
          rw [hM_eq]
          exact richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₂_re
            (inv_norm_riemannZeta_le (by linarith)) (hball_ζ him1))
      rw [hs₂_re] at hbdζ
      have hnn := sum_nonneg fun r hr ↦ zeta_blaschke_term_nonneg (t₀ := 2 * t) hη_pos hR_pos hr
      have hstep := H1Lichtman.neg_re_logDeriv_trivChar_le (q := q) (s := s₂) (by linarith)
      rw [hsq]
      linarith
    · have hbd2 := neg_re_logDeriv_LFunction_le_of_ball_bound hsq (s₀ := s₂)
        (by linarith) hR_pos hM_ge2 (by
          rw [hM_eq]
          exact richert_ball_ratio_bound hCR1 hH16 hη_pos hη_half hs₂_re
            (inv_norm_LFunction_le (χ ^ 2) (by linarith)) (hball2 hsq))
      rw [hs₂_re] at hbd2
      have hnn := sum_nonneg fun r hr ↦
        dirichlet_blaschke_term_nonneg hsq (t₀ := 2 * t) hη_pos hR_pos hr
      linarith
  have h0_bd : -(logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ 1 / η + C₀ := by
    simpa only [add_sub_cancel_left] using
      hpole (1 + η) (by linarith only [hη_pos]) (by linarith only [hη_half])
  have h341 := three_four_one_logDeriv_LFunction_nonneg χ (σ := 1 + η) (by linarith only [hη_pos]) t
  have hcomb : 15 / (4 * (1 + η - β)) ≤ 13 / (4 * η) := by
    have h4 : 4 * (15 / (16 * (1 + η - β))) = 15 / (4 * (1 + η - β)) := by
      have hx : 1 + η - β ≠ 0 := by linarith only [hη_pos, hs_ge1]
      field_simp [hx]; ring
    have h3 : 3 * (1 / η) + 1 / (4 * η) = 13 / (4 * η) := by
      field_simp [hη_pos.ne']; ring
    have h5 : 40 * Real.log M / R = 4 * (8 * Real.log M / R) + 8 * Real.log M / R := by ring
    linarith only [h0_bd, h1_bd, h2_bd, h341, hkey, hK₀_ge, h4, h3, h5]
  rw [div_le_div_iff₀ (by linarith only [hη_pos, hs_ge1]) (by linarith only [hη_pos])] at hcomb
  linarith only [hcomb, h1mβ_le, hη_pos]


end DirichletCharacter

#print axioms H1Lichtman.neg_re_logDeriv_trivChar_le
#print axioms DirichletCharacter.zero_free_of_params_q
