/-
# Três círculos para o logaritmo de uma função sem zeros numa bola   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo é o passo analítico
  abstrato: para H holomorfa e sem zeros numa bola, um logaritmo holomorfo g de H, a cota de
  Borel–Carathéodory para g, e a interpolação de Hadamard entre dois círculos (três retas ∘ exp).

DEFINIÇÕES
  cotaBC M r ρ ℓ = 2Mr/(ρ − r) + (ℓ + π)(ρ + r)/(ρ − r).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `existe_log_bola` : H holomorfa e sem zeros em B(c, R) ⟹ ∃ g holomorfa com e^g = H e g(c) = log H(c).
  * `bc_bola`         : Re g ≤ M em B(c, ρ) ⟹ |g(z)| ≤ 2Mr/(ρ − r) + |g(c)|(ρ + r)/(ρ − r) para |z − c| ≤ r < ρ.
  * `inv_dentro`      : para |s − c| ≤ r₁: |1/H(s)| ≤ exp(cotaBC m r₁ ρ ℓ₀).
  * `tres_circulos`   : para r₁ ≤ |s − c| ≤ r₃: |1/H(s)| ≤ exp(M₁^{1−θ}·M₃^{θ}),
                        M₁ = cotaBC m r₁ ρ ℓ₀, M₃ = cotaBC Mg r₃ R ℓ₀, θ = log(|s − c|/r₁)/log(r₃/r₁),
                        se log|H| ≤ Mg em B(c, R), log|H| ≤ m em B(c, ρ) e |log|H(c)|| ≤ ℓ₀.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas (Borel–Carathéodory, três retas de Hadamard e primitivas em bolas são do
    Mathlib).
-/
import H1GRHCresc
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Tactic

open Complex Metric

namespace H1Lichtman

/-- **Logaritmo holomorfo numa bola.** -/
theorem existe_log_bola {H : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hH : DifferentiableOn ℂ H (ball c R)) (hH0 : ∀ s ∈ ball c R, H s ≠ 0) (hR : 0 < R) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball c R) ∧
      (∀ s ∈ ball c R, Complex.exp (g s) = H s) ∧ g c = Complex.log (H c) := by
  have hc : c ∈ ball c R := mem_ball_self hR
  have hdH : DifferentiableOn ℂ (deriv H) (ball c R) := hH.deriv isOpen_ball
  have hf : DifferentiableOn ℂ (fun z => deriv H z / H z) (ball c R) := hdH.div hH hH0
  obtain ⟨F, hF⟩ := hf.isExactOn_ball
  have hFd : DifferentiableOn ℂ F (ball c R) :=
    fun z hz => (hF z hz).differentiableAt.differentiableWithinAt
  have hK : DifferentiableOn ℂ (fun z => H z * Complex.exp (-F z)) (ball c R) :=
    hH.mul hFd.neg.cexp
  have hK' : (ball c R).EqOn (deriv (fun z => H z * Complex.exp (-F z))) 0 := by
    intro z hz
    have hHz : HasDerivAt H (deriv H z) z :=
      (hH.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun z => H z * Complex.exp (-F z))
        (deriv H z * Complex.exp (-F z) + H z * (Complex.exp (-F z) * -(deriv H z / H z))) z :=
      hHz.mul ((hF z hz).neg.cexp)
    rw [h1.deriv]
    simp only [Pi.zero_apply]
    have hz0 := hH0 z hz
    field_simp
    ring
  have hconst : ∀ z ∈ ball c R, H z * Complex.exp (-F z) = H c * Complex.exp (-F c) :=
    fun z hz => isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c R).isPreconnected hK hK' hz hc
  refine ⟨fun z => F z - F c + Complex.log (H c), ?_, ?_, ?_⟩
  · exact (hFd.sub_const _).add_const _
  · intro z hz
    have h1 := hconst z hz
    have e : H z = H c * Complex.exp (-F c) * Complex.exp (F z) := by
      have h2 : H z * Complex.exp (-F z) * Complex.exp (F z)
          = H c * Complex.exp (-F c) * Complex.exp (F z) := by rw [h1]
      rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one] at h2
      exact h2
    show Complex.exp (F z - F c + Complex.log (H c)) = H z
    rw [Complex.exp_add, Complex.exp_sub, Complex.exp_log (hH0 c hc), e, Complex.exp_neg]
    field_simp
  · simp

/-- **Borel–Carathéodory** centrado em `c`, na forma usada adiante. -/
theorem bc_bola {g : ℂ → ℂ} {c : ℂ} {ρ M r : ℝ} (hg : DifferentiableOn ℂ g (ball c ρ))
    (hM : 0 < M) (hre : ∀ z ∈ ball c ρ, (g z).re ≤ M) (hr0 : 0 ≤ r) (hrρ : r < ρ)
    {z : ℂ} (hz : ‖z - c‖ ≤ r) :
    ‖g z‖ ≤ 2 * M * r / (ρ - r) + ‖g c‖ * (ρ + r) / (ρ - r) := by
  have hρ : 0 < ρ := by linarith
  have hfd : DifferentiableOn ℂ (fun w => g (c + w)) (ball 0 ρ) := by
    refine hg.comp ((differentiableOn_const c).add differentiableOn_id) ?_
    intro w hw
    simp only [mem_ball, dist_eq_norm, sub_zero] at hw ⊢
    simpa using hw
  have hfm : Set.MapsTo (fun w => g (c + w)) (ball 0 ρ) {z | z.re ≤ M} := by
    intro w hw
    apply hre
    simp only [mem_ball, dist_eq_norm, sub_zero] at hw ⊢
    simpa using hw
  have hw : z - c ∈ ball (0 : ℂ) ρ := by
    simp only [mem_ball, dist_eq_norm, sub_zero]; linarith
  have h := Complex.borelCaratheodory hM hfd hfm hρ hw
  simp only [add_sub_cancel, add_zero] at h
  set t := ‖z - c‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have hden : 0 < ρ - r := by linarith
  have h1 : 2 * M * t / (ρ - t) ≤ 2 * M * r / (ρ - r) :=
    div_le_div₀ (by positivity) (by nlinarith) hden (by linarith)
  have h2 : ‖g c‖ * (ρ + t) / (ρ - t) ≤ ‖g c‖ * (ρ + r) / (ρ - r) :=
    div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)) hden
      (by linarith)
  linarith

/-- A constante de Borel–Carathéodory. -/
noncomputable def cotaBC (M r ρ ℓ : ℝ) : ℝ :=
  2 * M * r / (ρ - r) + (ℓ + Real.pi) * (ρ + r) / (ρ - r)

theorem bc_com_log {H g : ℂ → ℂ} {c : ℂ} {R ρ M r ℓ₀ : ℝ}
    (hg : DifferentiableOn ℂ g (ball c R)) (hexp : ∀ s ∈ ball c R, Complex.exp (g s) = H s)
    (hgc : ‖g c‖ ≤ ℓ₀ + Real.pi) (hρR : ρ ≤ R)
    (hM : 0 < M) (hbound : ∀ s ∈ ball c ρ, Real.log ‖H s‖ ≤ M) (hr0 : 0 ≤ r) (hrρ : r < ρ)
    {z : ℂ} (hz : ‖z - c‖ ≤ r) : ‖g z‖ ≤ cotaBC M r ρ ℓ₀ := by
  have hre : ∀ z ∈ ball c ρ, (g z).re ≤ M := by
    intro w hw
    have hwR : w ∈ ball c R := ball_subset_ball hρR hw
    have e : Real.log ‖H w‖ = (g w).re := by
      rw [← hexp w hwR, Complex.norm_exp, Real.log_exp]
    rw [← e]; exact hbound w hw
  have h := bc_bola (hg.mono (ball_subset_ball hρR)) hM hre hr0 hrρ hz
  have hden : 0 < ρ - r := by linarith
  have h2 : ‖g c‖ * (ρ + r) / (ρ - r) ≤ (ℓ₀ + Real.pi) * (ρ + r) / (ρ - r) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hgc (by linarith)) hden.le
  unfold cotaBC
  linarith

/-- `‖log H(c)‖ ≤ |log|H(c)|| + π`. -/
theorem norm_log_le (w : ℂ) : ‖Complex.log w‖ ≤ |Real.log ‖w‖| + Real.pi := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.log_re, Complex.log_im]
  have : |Complex.arg w| ≤ Real.pi := Complex.abs_arg_le_pi w
  linarith

theorem norm_inv_le_exp_norm {H g : ℂ → ℂ} {s : ℂ} (h : Complex.exp (g s) = H s) :
    ‖(H s)⁻¹‖ ≤ Real.exp ‖g s‖ := by
  rw [← h, ← Complex.exp_neg, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  have := Complex.abs_re_le_norm (g s)
  simp only [neg_re]
  linarith [neg_abs_le (g s).re]

/-- **A cota dentro do círculo interno.** -/
theorem inv_dentro {H : ℂ → ℂ} {c : ℂ} {R ρ r₁ m ℓ₀ : ℝ}
    (hH : DifferentiableOn ℂ H (ball c R)) (hH0 : ∀ s ∈ ball c R, H s ≠ 0)
    (hr₁ : 0 < r₁) (hr₁ρ : r₁ < ρ) (hρR : ρ ≤ R) (hm : 0 < m)
    (hsmall : ∀ s ∈ ball c ρ, Real.log ‖H s‖ ≤ m)
    (hc : |Real.log ‖H c‖| ≤ ℓ₀) {s : ℂ} (hs1 : ‖s - c‖ ≤ r₁) :
    ‖(H s)⁻¹‖ ≤ Real.exp (cotaBC m r₁ ρ ℓ₀) := by
  have hR : 0 < R := by linarith
  obtain ⟨g, hg, hexp, hgc0⟩ := existe_log_bola hH hH0 hR
  have hgc : ‖g c‖ ≤ ℓ₀ + Real.pi := by rw [hgc0]; linarith [norm_log_le (H c)]
  have hsR : s ∈ ball c R := by
    rw [mem_ball, dist_eq_norm]; linarith
  have h1 := bc_com_log hg hexp hgc hρR hm hsmall hr₁.le hr₁ρ hs1
  exact (norm_inv_le_exp_norm (hexp s hsR)).trans (Real.exp_le_exp.mpr h1)

open Complex.HadamardThreeLines in
/-- **Três círculos** para `1/H`. -/
theorem tres_circulos {H : ℂ → ℂ} {c : ℂ} {R ρ r₁ r₃ Mg m ℓ₀ : ℝ}
    (hH : DifferentiableOn ℂ H (ball c R)) (hH0 : ∀ s ∈ ball c R, H s ≠ 0)
    (hr₁ : 0 < r₁) (hr₁ρ : r₁ < ρ) (hρR : ρ ≤ R) (hr₁₃ : r₁ < r₃) (hr₃R : r₃ < R)
    (hMg : 0 < Mg) (hm : 0 < m)
    (hbig : ∀ s ∈ ball c R, Real.log ‖H s‖ ≤ Mg)
    (hsmall : ∀ s ∈ ball c ρ, Real.log ‖H s‖ ≤ m)
    (hc : |Real.log ‖H c‖| ≤ ℓ₀) {s : ℂ} (hs1 : r₁ ≤ ‖s - c‖) (hs3 : ‖s - c‖ ≤ r₃) :
    ‖(H s)⁻¹‖ ≤ Real.exp (cotaBC m r₁ ρ ℓ₀ ^ (1 - Real.log (‖s - c‖ / r₁) / Real.log (r₃ / r₁)) *
      cotaBC Mg r₃ R ℓ₀ ^ (Real.log (‖s - c‖ / r₁) / Real.log (r₃ / r₁))) := by
  have hR : 0 < R := by linarith
  obtain ⟨g, hg, hexp, hgc0⟩ := existe_log_bola hH hH0 hR
  have hgc : ‖g c‖ ≤ ℓ₀ + Real.pi := by rw [hgc0]; linarith [norm_log_le (H c)]
  have hbig' : ∀ s ∈ ball c R, Real.log ‖H s‖ ≤ Mg := hbig
  -- cotas nos dois círculos
  have hM1 : ∀ z : ℂ, ‖z - c‖ ≤ r₁ → ‖g z‖ ≤ cotaBC m r₁ ρ ℓ₀ :=
    fun z hz => bc_com_log hg hexp hgc hρR hm hsmall hr₁.le hr₁ρ hz
  have hM3 : ∀ z : ℂ, ‖z - c‖ ≤ r₃ → ‖g z‖ ≤ cotaBC Mg r₃ R ℓ₀ :=
    fun z hz => bc_com_log hg hexp hgc le_rfl hMg hbig' (by linarith) hr₃R hz
  -- a faixa
  set l : ℝ := Real.log r₁ with hl
  set u : ℝ := Real.log r₃ with hu
  have hlu : l < u := Real.log_lt_log hr₁ hr₁₃
  set P : ℂ → ℂ := fun w => c + Complex.exp ((l : ℂ) + ((u - l : ℝ) : ℂ) * w) with hP
  have hPn : ∀ w : ℂ, ‖P w - c‖ = Real.exp (l + (u - l) * w.re) := by
    intro w
    simp only [hP, add_sub_cancel_left, Complex.norm_exp]
    congr 1
    simp
  have hPin : ∀ w ∈ verticalClosedStrip 0 1, ‖P w - c‖ ≤ r₃ := by
    intro w hw
    rw [hPn]
    have h1 : w.re ≤ 1 := hw.2
    have h2 : l + (u - l) * w.re ≤ u := by nlinarith
    calc Real.exp (l + (u - l) * w.re) ≤ Real.exp u := Real.exp_le_exp.mpr h2
      _ = r₃ := Real.exp_log (by linarith)
  set Gf : ℂ → ℂ := fun w => g (P w) with hGf
  have hdiff : DifferentiableOn ℂ Gf (verticalClosedStrip 0 1) := by
    intro w hw
    have hPw : P w ∈ ball c R := by
      rw [mem_ball, dist_eq_norm]; linarith [hPin w hw]
    have hgd : DifferentiableAt ℂ g (P w) := hg.differentiableAt (isOpen_ball.mem_nhds hPw)
    have hPd : DifferentiableAt ℂ P w := by
      simp only [hP]
      exact (differentiableAt_const _).add
        ((differentiableAt_const _ |>.add ((differentiableAt_const _).mul differentiableAt_id)).cexp)
    exact (hgd.comp w hPd).differentiableWithinAt
  have hclos : closure (verticalStrip 0 1) ⊆ verticalClosedStrip 0 1 := by
    apply closure_minimal
    · intro w hw; exact ⟨hw.1.le, hw.2.le⟩
    · exact isClosed_Icc.preimage continuous_re
  have hd : DiffContOnCl ℂ Gf (verticalStrip 0 1) :=
    ⟨hdiff.mono (fun w hw => ⟨hw.1.le, hw.2.le⟩), hdiff.continuousOn.mono hclos⟩
  have hB : BddAbove ((norm ∘ Gf) '' verticalClosedStrip 0 1) := by
    refine ⟨cotaBC Mg r₃ R ℓ₀, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    exact hM3 (P w) (hPin w hw)
  have ha : ∀ z ∈ Complex.re ⁻¹' {0}, ‖Gf z‖ ≤ cotaBC m r₁ ρ ℓ₀ := by
    intro w hw
    have hw0 : w.re = 0 := hw
    apply hM1
    rw [hPn, hw0, mul_zero, add_zero, hl, Real.exp_log hr₁]
  have hb : ∀ z ∈ Complex.re ⁻¹' {1}, ‖Gf z‖ ≤ cotaBC Mg r₃ R ℓ₀ := by
    intro w hw
    have hw1 : w.re = 1 := hw
    apply hM3
    rw [hPn, hw1, mul_one, show l + (u - l) = u by ring, hu, Real.exp_log (by linarith)]
  -- o ponto
  have hsc : s - c ≠ 0 := by
    intro h; rw [h, norm_zero] at hs1; linarith
  set w₀ : ℂ := (Complex.log (s - c) - (l : ℂ)) / ((u - l : ℝ) : ℂ) with hw₀
  have hul : ((u - l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (show u - l ≠ 0 by linarith)
  have hPw₀ : P w₀ = s := by
    simp only [hP, hw₀]
    rw [mul_div_cancel₀ _ hul, add_sub_cancel, Complex.exp_log hsc, add_sub_cancel]
  have hrew : w₀.re = Real.log (‖s - c‖ / r₁) / Real.log (r₃ / r₁) := by
    rw [hw₀, Complex.div_ofReal_re, Complex.sub_re, Complex.log_re, Complex.ofReal_re,
      Real.log_div (by positivity) hr₁.ne', Real.log_div (by linarith) hr₁.ne']
  have hlog1 : 0 ≤ Real.log (‖s - c‖ / r₁) := Real.log_nonneg (by rw [le_div_iff₀ hr₁]; linarith)
  have hlog2 : Real.log (‖s - c‖ / r₁) ≤ Real.log (r₃ / r₁) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hs3 hr₁.le)
  have hlog3 : 0 < Real.log (r₃ / r₁) := Real.log_pos (by rw [lt_div_iff₀ hr₁]; linarith)
  have hw₀mem : w₀ ∈ verticalClosedStrip 0 1 := by
    show w₀.re ∈ Set.Icc (0 : ℝ) 1
    rw [hrew]
    exact ⟨div_nonneg hlog1 hlog3.le, (div_le_one hlog3).mpr hlog2⟩
  have h3 := norm_le_interp_of_mem_verticalClosedStrip₀₁' Gf hw₀mem hd hB ha hb
  have hGw₀ : Gf w₀ = g s := by simp only [hGf, hPw₀]
  rw [hGw₀, hrew] at h3
  have hsR : s ∈ ball c R := by rw [mem_ball, dist_eq_norm]; linarith
  exact (norm_inv_le_exp_norm (hexp s hsR)).trans (Real.exp_le_exp.mpr h3)

end H1Lichtman

#print axioms H1Lichtman.existe_log_bola
#print axioms H1Lichtman.bc_bola
#print axioms H1Lichtman.inv_dentro
#print axioms H1Lichtman.tres_circulos
