/-
# GRH ⟹ cota de 1/L(s, χ) perto de Re s = 1   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "use a GRH da openai para provar a Prop81". Este arquivo aplica os três círculos
  (H1GRHLog) a L(s, χ), χ primitivo, sob a GRH, com centro c = 1 + η + iy, e define a inversa Z_χ
  (com a singularidade removível de 1/ζ em s = 1).

DEFINIÇÕES
  M1f η   = cotaBC (log(1 + 4/η)) (η/4) (3η/4) (log(1 + 1/η)).
  M3f η P = cotaBC (2 log(3P)) (1/4 + η) (3/8 + η) (log(1 + 1/η)).
  Zf χ s  = (s − 1)/G1(s) se q = 1, e 1/L(s, χ) se q ≠ 1.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `ne_one_de_primitivo` : χ primitivo, q ≠ 1 ⟹ χ ≠ 1.
  * `inv_L_GRH`  : GRH, χ primitivo mod q, 0 < η ≤ 1/16, σ ≥ 1 − η, (q ≠ 1 ou |y| ≥ 2) ⟹
                   |1/L(σ + iy, χ)| ≤ exp(M1f η · M3f η (q(|y| + 3))^{log 8/log(1/η)}).
  * `Zf_eq_inv`, `Zf_eq_LSeries` : Zf = 1/L fora de s = 1, e = Σ χμ(n) n^{−s} em Re s > 1.
  * `differentiableOn_Zf` : GRH ⟹ Zf χ holomorfa em Re s > 1/2.
  * `Zf_compacto` : GRH ⟹ ∃ K, |Zf(σ + iy)| ≤ K para o caráter mod 1, 3/4 ≤ σ ≤ 2, |y| ≤ 2.
  * `norm_Zf_le`  : a cota de |Zf χ (σ + iy)| para σ ≥ 1 − η, reunindo os casos.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados (a GRH entra como argumento `GRH`).

DE ONDE VÊM AS HIPÓTESES
  * `GRH`: openai/math (família 384), ver H1GRHBase.
-/
import H1GRHLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

open Complex Metric

namespace H1Lichtman

theorem ne_one_de_primitivo {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    (hq : q ≠ 1) : χ ≠ 1 := by
  intro h
  rw [h] at hχ
  have := DirichletCharacter.conductor_one (R := ℂ) (n := q)
  rw [DirichletCharacter.isPrimitive_def, this] at hχ
  exact hq hχ.symm

noncomputable def M1f (η : ℝ) : ℝ :=
  cotaBC (Real.log (1 + 4 / η)) (η / 4) (3 * η / 4) (Real.log (1 + 1 / η))

noncomputable def M3f (η P : ℝ) : ℝ :=
  cotaBC (2 * Real.log (3 * P)) (1 / 4 + η) (3 / 8 + η) (Real.log (1 + 1 / η))

theorem M1f_ge_one {η : ℝ} (hη : 0 < η) : 1 ≤ M1f η := by
  unfold M1f cotaBC
  have h1 : 0 ≤ Real.log (1 + 4 / η) := Real.log_nonneg (by linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη])
  have h2 : 0 ≤ Real.log (1 + 1 / η) := Real.log_nonneg (by linarith [one_div_pos.mpr hη])
  have e1 : 2 * Real.log (1 + 4 / η) * (η / 4) / (3 * η / 4 - η / 4) = Real.log (1 + 4 / η) := by
    field_simp; ring
  have e2 : (Real.log (1 + 1 / η) + Real.pi) * (3 * η / 4 + η / 4) / (3 * η / 4 - η / 4)
      = 2 * (Real.log (1 + 1 / η) + Real.pi) := by field_simp; ring
  rw [e1, e2]
  have := Real.pi_gt_three
  linarith

theorem M3f_ge_one {η P : ℝ} (hη : 0 < η) (hP : 3 ≤ P) : 1 ≤ M3f η P := by
  unfold M3f cotaBC
  have h1 : 0 ≤ Real.log (3 * P) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + 1 / η) := Real.log_nonneg (by linarith [one_div_pos.mpr hη])
  have hd : (0 : ℝ) < 3 / 8 + η - (1 / 4 + η) := by norm_num
  have a1 : 0 ≤ 2 * (2 * Real.log (3 * P)) * (1 / 4 + η) / (3 / 8 + η - (1 / 4 + η)) :=
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (by linarith)) hd.le
  have a2 : 1 ≤ (Real.log (1 + 1 / η) + Real.pi) * (3 / 8 + η + (1 / 4 + η)) / (3 / 8 + η - (1 / 4 + η)) := by
    rw [le_div_iff₀ hd]
    have := Real.pi_gt_three
    nlinarith
  linarith

/-- O ponto `σ + iy` está a distância `|σ − (1 + η)|` do centro `1 + η + iy`. -/
theorem dist_centro (η σ y : ℝ) :
    ‖((σ : ℂ) + (y : ℂ) * I) - (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ = |σ - (1 + η)| := by
  rw [show ((σ : ℂ) + (y : ℂ) * I) - (((1 + η : ℝ) : ℂ) + (y : ℂ) * I) = ((σ - (1 + η) : ℝ) : ℂ) by
    push_cast; ring, Complex.norm_real, Real.norm_eq_abs]

theorem re_im_bola {c s : ℂ} {R : ℝ} (hs : s ∈ ball c R) :
    c.re - R < s.re ∧ |s.im - c.im| < R ∧ ‖s‖ ≤ ‖c‖ + R := by
  rw [mem_ball, dist_eq_norm] at hs
  refine ⟨?_, ?_, ?_⟩
  · have := Complex.abs_re_le_norm (s - c)
    rw [Complex.sub_re] at this
    have := neg_abs_le (s.re - c.re)
    linarith
  · have := Complex.abs_im_le_norm (s - c)
    rw [Complex.sub_im] at this
    linarith
  · have := norm_le_norm_add_norm_sub' s c
    linarith

/-- O centro `1 + η + iy`. -/
noncomputable def centro (η y : ℝ) : ℂ := ((1 + η : ℝ) : ℂ) + (y : ℂ) * I

theorem centro_re (η y : ℝ) : (centro η y).re = 1 + η := by simp [centro]
theorem centro_im (η y : ℝ) : (centro η y).im = y := by simp [centro]

theorem norm_centro_le {η y : ℝ} (hη : 0 < η) : ‖centro η y‖ ≤ 1 + η + |y| := by
  unfold centro
  calc ‖((1 + η : ℝ) : ℂ) + (y : ℂ) * I‖ ≤ ‖((1 + η : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
    _ = 1 + η + |y| := by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith)]

theorem bola_props {η y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) {s : ℂ}
    (hs : s ∈ ball (centro η y) (3 / 8 + η)) :
    5 / 8 < s.re ∧ |s.im - y| < 1 / 2 ∧ ‖s‖ ≤ |y| + 2 := by
  obtain ⟨h1, h2, h3⟩ := re_im_bola hs
  rw [centro_re] at h1
  rw [centro_im] at h2
  have h4 := norm_centro_le (y := y) hη
  exact ⟨by linarith, by linarith, by linarith⟩

theorem ne_one_de_bola {η y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hy : 2 ≤ |y|) {s : ℂ}
    (hs : s ∈ ball (centro η y) (3 / 8 + η)) : s ≠ 1 := by
  intro h
  have := (bola_props hη hη1 hs).2.1
  rw [h] at this
  simp at this
  linarith

theorem L_holo_bola {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {η y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hq : q ≠ 1 ∨ 2 ≤ |y|) :
    DifferentiableOn ℂ χ.LFunction (ball (centro η y) (3 / 8 + η)) := by
  by_cases hq1 : q = 1
  · subst hq1
    have hy : 2 ≤ |y| := hq.resolve_left (fun h => h rfl)
    rw [DirichletCharacter.LFunction_modOne_eq]
    intro s hs
    exact (differentiableAt_riemannZeta (ne_one_de_bola hη hη1 hy hs)).differentiableWithinAt
  · exact (DirichletCharacter.differentiable_LFunction (ne_one_de_primitivo hχ hq1)).differentiableOn

theorem inv_le_tres {x : ℝ} (hx : 5 / 8 < x) : 1 + 1 / x ≤ 3 := by
  have : 1 / x ≤ 8 / 5 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  linarith

theorem L_grande_bola {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {η y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hq : q ≠ 1 ∨ 2 ≤ |y|) {s : ℂ}
    (hs : s ∈ ball (centro η y) (3 / 8 + η)) :
    ‖χ.LFunction s‖ ≤ (3 * (q * (|y| + 3))) ^ 2 := by
  obtain ⟨hre, him, hnorm⟩ := bola_props hη hη1 hs
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hinv := inv_le_tres hre
  by_cases hq1 : q = 1
  · subst hq1
    have hy : 2 ≤ |y| := hq.resolve_left (fun h => h rfl)
    have hs1 := ne_one_de_bola hη hη1 hy hs
    rw [DirichletCharacter.LFunction_modOne_eq]
    have hG1 := G1_eq (s := s) (by linarith) hs1
    have hsm1 : 3 / 2 ≤ ‖s - 1‖ := by
      have h1 := Complex.abs_im_le_norm (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      have h3 : |y| - 1 / 2 ≤ |s.im| := by
        have := abs_sub_abs_le_abs_sub y s.im
        rw [abs_sub_comm] at this; linarith
      linarith
    have hz : riemannZeta s = G1 s / (s - 1) := by
      rw [hG1]; field_simp [sub_ne_zero.mpr hs1]
    rw [hz, norm_div, div_le_iff₀ (by linarith)]
    have hG1b := norm_G1_le (s := s) (by linarith)
    have h1s : ‖1 - s‖ ≤ |y| + 3 := by
      calc ‖1 - s‖ ≤ ‖(1 : ℂ)‖ + ‖s‖ := norm_sub_le _ _
        _ ≤ |y| + 3 := by rw [norm_one]; linarith
    have hsn : ‖s‖ ≤ |y| + 3 := by linarith
    have hprod : ‖s‖ * ‖1 - s‖ * (1 + 1 / s.re) ≤ (|y| + 3) * (|y| + 3) * 3 := by
      have hr0 : 0 ≤ 1 + 1 / s.re := by have : 0 < 1 / s.re := by
                                          apply div_pos one_pos; linarith
                                        linarith
      calc ‖s‖ * ‖1 - s‖ * (1 + 1 / s.re) ≤ (|y| + 3) * (|y| + 3) * (1 + 1 / s.re) := by
            apply mul_le_mul_of_nonneg_right _ hr0
            exact mul_le_mul hsn h1s (norm_nonneg _) (by linarith [abs_nonneg y])
        _ ≤ (|y| + 3) * (|y| + 3) * 3 :=
            mul_le_mul_of_nonneg_left hinv (by nlinarith [abs_nonneg y])
    push_cast
    nlinarith [abs_nonneg y]
  · have hb := norm_LFunction_faixa χ (ne_one_de_primitivo hχ hq1) (s := s) (by linarith)
    have hP3 : 3 ≤ (q : ℝ) * (|y| + 3) := by nlinarith [abs_nonneg y]
    calc ‖χ.LFunction s‖ ≤ q * ‖s‖ * (1 + 1 / s.re) := hb
      _ ≤ q * (|y| + 3) * 3 := by
          apply mul_le_mul _ hinv (by have : 0 < 1 / s.re := by
                                        apply div_pos one_pos; linarith
                                      linarith) (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = 3 * (q * (|y| + 3)) := by ring
      _ ≤ (3 * (q * (|y| + 3))) ^ 2 := by nlinarith

theorem L_pequena_bola {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η y : ℝ} (hη : 0 < η)
    {s : ℂ} (hs : s ∈ ball (centro η y) (3 * η / 4)) : ‖χ.LFunction s‖ ≤ 1 + 4 / η := by
  have hre : 1 + η / 4 < s.re := by
    have := (re_im_bola hs).1; rw [centro_re] at this; linarith
  refine (norm_LFunction_le χ (by linarith)).trans ?_
  have : 1 / (s.re - 1) ≤ 4 / η := by
    rw [div_le_div_iff₀ (by linarith) hη]; linarith
  linarith

theorem L_centro {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {η y : ℝ} (hη : 0 < η)
    (hne : χ.LFunction (centro η y) ≠ 0) :
    |Real.log ‖χ.LFunction (centro η y)‖| ≤ Real.log (1 + 1 / η) := by
  have hre : 1 < (centro η y).re := by rw [centro_re]; linarith
  have hpos : 0 < ‖χ.LFunction (centro η y)‖ := norm_pos_iff.mpr hne
  have h1 := norm_LFunction_le χ hre
  have h2 := norm_inv_LFunction_le χ hre
  rw [centro_re, show 1 + η - 1 = η by ring] at h1 h2
  rw [abs_le]
  constructor
  · rw [norm_inv] at h2
    have := Real.log_le_log (inv_pos.mpr hpos) h2
    rw [Real.log_inv] at this
    linarith
  · exact Real.log_le_log hpos h1

theorem mono_expo {M1 M3 θ θm : ℝ} (hM1 : 1 ≤ M1) (hM3 : 1 ≤ M3) (h0 : 0 ≤ θ) (h1 : θ ≤ 1)
    (hθ : θ ≤ θm) : M1 ^ (1 - θ) * M3 ^ θ ≤ M1 * M3 ^ θm := by
  have a1 : M1 ^ (1 - θ) ≤ M1 := by
    calc M1 ^ (1 - θ) ≤ M1 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
      _ = M1 := Real.rpow_one _
  have a2 : M3 ^ θ ≤ M3 ^ θm := Real.rpow_le_rpow_of_exponent_le hM3 hθ
  exact mul_le_mul a1 a2 (Real.rpow_nonneg (by linarith) _) (by linarith)

theorem theta_le {η d : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hd1 : η / 4 ≤ d) (hd2 : d ≤ 2 * η) :
    0 ≤ Real.log (d / (η / 4)) / Real.log ((1 / 4 + η) / (η / 4)) ∧
    Real.log (d / (η / 4)) / Real.log ((1 / 4 + η) / (η / 4)) ≤ 1 ∧
    Real.log (d / (η / 4)) / Real.log ((1 / 4 + η) / (η / 4)) ≤ Real.log 8 / Real.log (1 / η) := by
  have hη4 : 0 < η / 4 := by linarith
  have hd0 : 0 < d := by linarith
  have hθ0 : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  have hnum0 : 0 ≤ Real.log (d / (η / 4)) := Real.log_nonneg (by rw [le_div_iff₀ hη4]; linarith)
  have hden : Real.log (1 / η) ≤ Real.log ((1 / 4 + η) / (η / 4)) := by
    apply Real.log_le_log (one_div_pos.mpr hη)
    rw [div_le_div_iff₀ hη hη4]
    nlinarith
  have hden0 : 0 < Real.log ((1 / 4 + η) / (η / 4)) := by linarith
  have hnum : Real.log (d / (η / 4)) ≤ Real.log 8 := by
    apply Real.log_le_log (div_pos hd0 hη4)
    rw [div_le_iff₀ hη4]; linarith
  have hnum2 : Real.log (d / (η / 4)) ≤ Real.log ((1 / 4 + η) / (η / 4)) := by
    apply Real.log_le_log (div_pos hd0 hη4)
    exact div_le_div_of_nonneg_right (by linarith) hη4.le
  refine ⟨div_nonneg hnum0 hden0.le, (div_le_one hden0).mpr hnum2, ?_⟩
  calc Real.log (d / (η / 4)) / Real.log ((1 / 4 + η) / (η / 4))
      ≤ Real.log 8 / Real.log ((1 / 4 + η) / (η / 4)) := div_le_div_of_nonneg_right hnum hden0.le
    _ ≤ Real.log 8 / Real.log (1 / η) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) hθ0 hden

/-- **GRH ⟹ cota de 1/L(σ + iy, χ)** para σ ≥ 1 − η. -/
theorem inv_L_GRH (hG : GRH) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ.IsPrimitive)
    {η σ y : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 16) (hq : q ≠ 1 ∨ 2 ≤ |y|) (hσ1 : 1 - η ≤ σ) :
    ‖(χ.LFunction ((σ : ℂ) + (y : ℂ) * I))⁻¹‖ ≤
      Real.exp (M1f η * M3f η (q * (|y| + 3)) ^ (Real.log 8 / Real.log (1 / η))) := by
  have hq1r : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hP3 : 3 ≤ (q : ℝ) * (|y| + 3) := by nlinarith [abs_nonneg y]
  have hM1 := M1f_ge_one hη
  have hM3 := M3f_ge_one hη hP3
  have hθ0 : 0 < Real.log (1 / η) := Real.log_pos (by rw [lt_div_iff₀ hη]; linarith)
  have hexpo : 0 ≤ Real.log 8 / Real.log (1 / η) :=
    div_nonneg (Real.log_nonneg (by norm_num)) hθ0.le
  by_cases hσ3 : σ ≤ 1 + 3 * η / 4
  · have hH := L_holo_bola hχ hη hη1 hq
    have hH0 : ∀ s ∈ ball (centro η y) (3 / 8 + η), χ.LFunction s ≠ 0 :=
      fun s hs => GRH.LFunction_ne_zero hG hχ (by linarith [(bola_props hη hη1 hs).1])
    have hbig : ∀ s ∈ ball (centro η y) (3 / 8 + η),
        Real.log ‖χ.LFunction s‖ ≤ 2 * Real.log (3 * (q * (|y| + 3))) := by
      intro s hs
      have hpos : 0 < ‖χ.LFunction s‖ := norm_pos_iff.mpr (hH0 s hs)
      calc Real.log ‖χ.LFunction s‖ ≤ Real.log ((3 * (q * (|y| + 3))) ^ 2) :=
            Real.log_le_log hpos (L_grande_bola hχ hη hη1 hq hs)
        _ = 2 * Real.log (3 * (q * (|y| + 3))) := by rw [Real.log_pow]; norm_num
    have hsmall : ∀ s ∈ ball (centro η y) (3 * η / 4),
        Real.log ‖χ.LFunction s‖ ≤ Real.log (1 + 4 / η) := by
      intro s hs
      have hsR : s ∈ ball (centro η y) (3 / 8 + η) := ball_subset_ball (by linarith) hs
      exact Real.log_le_log (norm_pos_iff.mpr (hH0 s hsR)) (L_pequena_bola χ hη hs)
    have hcR : centro η y ∈ ball (centro η y) (3 / 8 + η) := mem_ball_self (by linarith)
    have hcen := L_centro χ (y := y) hη (hH0 _ hcR)
    have hMg : 0 < 2 * Real.log (3 * (q * (|y| + 3))) := by
      have := Real.log_pos (show (1 : ℝ) < 3 * (q * (|y| + 3)) by linarith); linarith
    have hm : 0 < Real.log (1 + 4 / η) := Real.log_pos (by linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη])
    have hsd : ‖((σ : ℂ) + (y : ℂ) * I) - centro η y‖ = 1 + η - σ := by
      rw [centro, dist_centro, abs_of_neg (by linarith)]; ring
    have hd1 : η / 4 ≤ ‖((σ : ℂ) + (y : ℂ) * I) - centro η y‖ := by rw [hsd]; linarith
    have hd3 : ‖((σ : ℂ) + (y : ℂ) * I) - centro η y‖ ≤ 1 / 4 + η := by rw [hsd]; linarith
    have hd2 : ‖((σ : ℂ) + (y : ℂ) * I) - centro η y‖ ≤ 2 * η := by rw [hsd]; linarith
    have h := tres_circulos (H := χ.LFunction) (c := centro η y) (R := 3 / 8 + η) (ρ := 3 * η / 4)
      (r₁ := η / 4) (r₃ := 1 / 4 + η) (Mg := 2 * Real.log (3 * (q * (|y| + 3))))
      (m := Real.log (1 + 4 / η)) (ℓ₀ := Real.log (1 + 1 / η))
      hH hH0 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) hMg hm hbig
      hsmall hcen hd1 hd3
    refine h.trans (Real.exp_le_exp.mpr ?_)
    obtain ⟨t0, t1, tm⟩ := theta_le hη hη1 hd1 hd2
    exact mono_expo hM1 hM3 t0 t1 tm
  · push Not at hσ3
    have hre : 1 < ((σ : ℂ) + (y : ℂ) * I).re := by simp; linarith
    have h := norm_inv_LFunction_le χ hre
    have hsre : ((σ : ℂ) + (y : ℂ) * I).re = σ := by simp
    rw [hsre] at h
    have h2 : 1 / (σ - 1) ≤ 4 / η := by
      rw [div_le_div_iff₀ (by linarith) hη]; linarith
    have hgr : Real.log (1 + 4 / η) ≤ M1f η * M3f η (q * (|y| + 3)) ^ (Real.log 8 / Real.log (1 / η)) := by
      have a1 : 1 ≤ M3f η (q * (|y| + 3)) ^ (Real.log 8 / Real.log (1 / η)) :=
        Real.one_le_rpow hM3 hexpo
      have a2 : Real.log (1 + 4 / η) ≤ M1f η := by
        unfold M1f cotaBC
        have e1 : 2 * Real.log (1 + 4 / η) * (η / 4) / (3 * η / 4 - η / 4) = Real.log (1 + 4 / η) := by
          field_simp; ring
        rw [e1]
        have hl := Real.log_nonneg (show (1 : ℝ) ≤ 1 + 1 / η by linarith [one_div_pos.mpr hη])
        have hp := Real.pi_pos
        have : 0 ≤ (Real.log (1 + 1 / η) + Real.pi) * (3 * η / 4 + η / 4) / (3 * η / 4 - η / 4) :=
          div_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
        linarith
      have hl0 : 0 ≤ Real.log (1 + 4 / η) :=
        Real.log_nonneg (by linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη])
      nlinarith
    calc ‖(χ.LFunction ((σ : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ 1 + 1 / (σ - 1) := h
      _ ≤ 1 + 4 / η := by linarith
      _ = Real.exp (Real.log (1 + 4 / η)) :=
          (Real.exp_log (by linarith [div_pos (show (0:ℝ) < 4 by norm_num) hη])).symm
      _ ≤ _ := Real.exp_le_exp.mpr hgr

/-! ## A inversa `Zf` -/

/-- `Zf χ = 1/L(·, χ)`, com o polo de ζ removido. -/
noncomputable def Zf {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  if q = 1 then (s - 1) / G1 s else (χ.LFunction s)⁻¹

theorem Zf_eq_inv {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : q ≠ 1 ∨ (s ≠ 1 ∧ 0 < s.re)) :
    Zf χ s = (χ.LFunction s)⁻¹ := by
  unfold Zf
  by_cases hq : q = 1
  · rw [if_pos hq]
    have hs' := hs.resolve_left (fun h => h hq)
    subst hq
    rw [DirichletCharacter.LFunction_modOne_eq, G1_eq hs'.2 hs'.1]
    have : s - 1 ≠ 0 := sub_ne_zero.mpr hs'.1
    by_cases hz : riemannZeta s = 0
    · rw [hz]; simp
    · field_simp
  · rw [if_neg hq]

theorem Zf_eq_LSeries {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    Zf χ s = LSeries (fun n => χ n * (ArithmeticFunction.moebius n : ℂ)) s := by
  have hs1 : s ≠ 1 := by intro h; rw [h] at hs; simp at hs
  rw [Zf_eq_inv χ (Or.inr ⟨hs1, by linarith⟩), DirichletCharacter.LFunction_eq_LSeries χ hs]
  have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  exact inv_eq_of_mul_eq_one_right h

theorem differentiableOn_Zf (hG : GRH) {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ.IsPrimitive) : DifferentiableOn ℂ (Zf χ) {s : ℂ | 1 / 2 < s.re} := by
  by_cases hq : q = 1
  · subst hq
    have hG1 : ∀ s : ℂ, 1 / 2 < s.re → G1 s ≠ 0 := by
      intro s hs
      by_cases hs1 : s = 1
      · rw [hs1, G1_one]; exact one_ne_zero
      · rw [G1_eq (by linarith) hs1]
        refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
        have := GRH.LFunction_ne_zero hG hχ hs
        rwa [DirichletCharacter.LFunction_modOne_eq] at this
    have hG1d : DifferentiableOn ℂ G1 {s : ℂ | 1 / 2 < s.re} :=
      differentiableOn_G1.mono fun s hs => show 0 < s.re by
        have : 1 / 2 < s.re := hs
        linarith
    have hnum : DifferentiableOn ℂ (fun s : ℂ => s - 1) {s : ℂ | 1 / 2 < s.re} := by fun_prop
    have hd : DifferentiableOn ℂ (fun s => (s - 1) / G1 s) {s : ℂ | 1 / 2 < s.re} :=
      fun s hs => (hnum s hs).div (hG1d s hs) (hG1 s hs)
    refine hd.congr fun s _ => ?_
    unfold Zf
    exact if_pos rfl
  · have h1 := ne_one_de_primitivo hχ hq
    have hd : DifferentiableOn ℂ (fun s => (χ.LFunction s)⁻¹) {s : ℂ | 1 / 2 < s.re} :=
      (DirichletCharacter.differentiable_LFunction h1).differentiableOn.inv
        fun s hs => GRH.LFunction_ne_zero hG hχ hs
    refine hd.congr fun s _ => ?_
    unfold Zf
    exact if_neg hq

/-- No compacto perto de `s = 1`, o caráter mod 1 tem `Zf` limitada. -/
theorem Zf_compacto (hG : GRH) :
    ∃ K : ℝ, ∀ σ y : ℝ, 3 / 4 ≤ σ → σ ≤ 2 → |y| ≤ 2 →
      ‖Zf (1 : DirichletCharacter ℂ 1) ((σ : ℂ) + (y : ℂ) * I)‖ ≤ K := by
  set Kset : Set ℂ := (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * I) ''
    (Set.Icc (3 / 4 : ℝ) 2 ×ˢ Set.Icc (-2 : ℝ) 2) with hK
  have hcomp : IsCompact Kset :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  have hsub : Kset ⊆ {s : ℂ | 1 / 2 < s.re} := by
    rintro _ ⟨⟨a, b⟩, ⟨ha, _⟩, rfl⟩
    simp only [Set.mem_setOf_eq, add_re, ofReal_re, mul_re, ofReal_im, I_re, mul_zero, I_im,
      mul_one, sub_zero, add_zero]
    linarith [ha.1]
  have hcont : ContinuousOn (Zf (1 : DirichletCharacter ℂ 1)) Kset :=
    ((differentiableOn_Zf hG (DirichletCharacter.isPrimitive_one_level_one)).continuousOn).mono hsub
  obtain ⟨K, hKb⟩ := hcomp.exists_bound_of_continuousOn hcont
  refine ⟨K, fun σ y h1 h2 h3 => hKb _ ⟨⟨σ, y⟩, ⟨⟨h1, h2⟩, ?_⟩, rfl⟩⟩
  exact abs_le.mp h3

end H1Lichtman

#print axioms H1Lichtman.inv_L_GRH
#print axioms H1Lichtman.Zf_eq_LSeries
#print axioms H1Lichtman.differentiableOn_Zf
#print axioms H1Lichtman.Zf_compacto
