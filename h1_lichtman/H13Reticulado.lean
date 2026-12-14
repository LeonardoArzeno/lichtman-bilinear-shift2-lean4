/-
# A redução do reticulado Λ_D a uma caixa equilibrada   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean". Sub-etapa 1.3.1 (ferramentas): a redução de
  Lü–Wang–Wu (arXiv 2610.20242), (4.42)–(4.44). Para α com ‖kα‖ > Y^{−0,7} (1 ≤ k ≤ Y^{0,2}), o
  reticulado {(ℓ/Y, h + ℓα) : h, ℓ ∈ ℤ} tem vetor mais curto (norma do máximo) λ com
  Y^{−0,8} ≤ λ ≤ Y^{−1/2}; numa base reduzida v₁, v₂ todo ponto de norma ≤ c tem coordenadas
  |a| ≤ 3c/λ e |b| ≤ 2cYλ.

DEFINIÇÕES
  vetL Y α (h, ℓ) = (ℓ/Y, h + ℓα) ∈ ℝ²;  normaM (x, y) = max(|x|, |y|).
  DetR u w = u₁w₂ − u₂w₁ (determinante real); DetR (vetL k) (vetL k') = det(k, k')/Y.

O QUE ESTÁ PROVADO
  * `detR_vetL`: DetR (vetL Y α k) (vetL Y α k′) = det(k, k′)/Y.
  * `abs_detR_le`: |DetR u w| ≤ 2·normaM u·normaM w.
  * `existe_curto`: existe (h, ℓ) ≠ 0 com normaM (vetL Y α (h, ℓ)) ≤ Y^{−1/2}  (Dirichlet, Y ≥ 1).
  * `curto_grande`: sob a condição diofantina, todo (h, ℓ) ≠ 0 tem normaM ≥ Y^{−0,8}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; a condição diofantina é o primeiro teste de bom estado de LWW (4.14).
-/
import H13Vetores
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. O reticulado e o determinante real -/

/-- `vetL Y α (h, ℓ) = (ℓ/Y, h + ℓα)`. -/
noncomputable def vetL (Y α : ℝ) (k : ℤ × ℤ) : ℝ × ℝ := ((k.2 : ℝ) / Y, (k.1 : ℝ) + k.2 * α)

/-- A norma do máximo em ℝ². -/
noncomputable def normaM (u : ℝ × ℝ) : ℝ := max |u.1| |u.2|

/-- O determinante real `u₁w₂ − u₂w₁`. -/
noncomputable def DetR (u w : ℝ × ℝ) : ℝ := u.1 * w.2 - u.2 * w.1

theorem detR_vetL {Y : ℝ} (hY : Y ≠ 0) (α : ℝ) (k k' : ℤ × ℤ) :
    DetR (vetL Y α k) (vetL Y α k') = (detZ k' k : ℝ) / Y := by
  unfold DetR vetL detZ
  push_cast
  field_simp
  ring

theorem abs_detR_le (u w : ℝ × ℝ) : |DetR u w| ≤ 2 * normaM u * normaM w := by
  unfold DetR normaM
  have h1 : |u.1 * w.2| ≤ max |u.1| |u.2| * max |w.1| |w.2| := by
    rw [abs_mul]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (le_max_left _ _))
  have h2 : |u.2 * w.1| ≤ max |u.1| |u.2| * max |w.1| |w.2| := by
    rw [abs_mul]
    exact mul_le_mul (le_max_right _ _) (le_max_left _ _) (abs_nonneg _)
      ((abs_nonneg _).trans (le_max_right _ _))
  calc |u.1 * w.2 - u.2 * w.1| ≤ |u.1 * w.2| + |u.2 * w.1| := abs_sub _ _
    _ ≤ _ := by linarith

/-! ## 2. O vetor mais curto: cotas superior e inferior -/

/-- **Dirichlet**: existe um vetor não nulo de norma ≤ Y^{−1/2}. -/
theorem existe_curto {Y : ℝ} (hY : 1 ≤ Y) (α : ℝ) :
    ∃ k : ℤ × ℤ, k ≠ 0 ∧ normaM (vetL Y α k) ≤ Y ^ (-(1 / 2 : ℝ)) := by
  set N : ℕ := ⌊Y ^ (1 / 2 : ℝ)⌋₊ with hN
  have hY0 : 0 < Y := by linarith
  have hs : 1 ≤ Y ^ (1 / 2 : ℝ) := Real.one_le_rpow hY (by norm_num)
  have hN1 : 1 ≤ N := by rw [hN]; exact Nat.le_floor (by exact_mod_cast hs)
  obtain ⟨j, k, hk0, hkN, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α (by omega : 0 < N)
  refine ⟨(-j, k), fun h => by
    have := congrArg Prod.snd h
    simp at this
    omega, ?_⟩
  unfold normaM vetL
  have hsq : Y ^ (1 / 2 : ℝ) * Y ^ (1 / 2 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]; norm_num
  have hneg : Y ^ (-(1 / 2 : ℝ)) = 1 / Y ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hY0.le, inv_eq_one_div]
  have hNle : (N : ℝ) ≤ Y ^ (1 / 2 : ℝ) := Nat.floor_le (by positivity)
  have hNlt : Y ^ (1 / 2 : ℝ) < N + 1 := Nat.lt_floor_add_one _
  refine max_le ?_ ?_
  · -- |k/Y| ≤ N/Y ≤ Y^{−1/2}
    simp only
    rw [abs_div, abs_of_pos hY0, hneg]
    have hk : |(k : ℝ)| ≤ N := by
      rw [abs_of_pos (by exact_mod_cast hk0)]; exact_mod_cast hkN
    rw [div_le_div_iff₀ hY0 (by positivity)]
    nlinarith [hsq]
  · -- |−j + kα| ≤ 1/(N+1) ≤ Y^{−1/2}
    simp only
    push_cast
    have e : -(j : ℝ) + k * α = k * α - j := by ring
    rw [e, hneg]
    refine hjk.trans ?_
    exact one_div_le_one_div_of_le (by positivity) hNlt.le

/-- **A condição diofantina impede vetores curtos**: ‖kα‖ > Y^{−0,7} para 1 ≤ k ≤ Y^{0,2}
implica normaM ≥ Y^{−0,8} para todo vetor não nulo (Y ≥ 1). -/
theorem curto_grande {Y α : ℝ} (hY : 1 ≤ Y)
    (hdio : ∀ k : ℤ, 1 ≤ k → (k : ℝ) ≤ Y ^ (0.2 : ℝ) → ∀ j : ℤ, Y ^ (-(0.7 : ℝ)) < |k * α - j|)
    {k : ℤ × ℤ} (hk : k ≠ 0) : Y ^ (-(0.8 : ℝ)) ≤ normaM (vetL Y α k) := by
  have hY0 : 0 < Y := by linarith
  by_contra hlt
  push Not at hlt
  unfold normaM vetL at hlt
  have h1 : |(k.2 : ℝ) / Y| < Y ^ (-(0.8 : ℝ)) := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : |(k.1 : ℝ) + k.2 * α| < Y ^ (-(0.8 : ℝ)) := lt_of_le_of_lt (le_max_right _ _) hlt
  have h08 : Y ^ (-(0.8 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  have h07 : Y ^ (-(0.8 : ℝ)) ≤ Y ^ (-(0.7 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hY (by norm_num)
  -- k₂ ≠ 0: senão |k₁| < 1 e k = 0
  have hk2 : k.2 ≠ 0 := by
    intro h0
    rw [h0] at h2
    simp at h2
    have : k.1 = 0 := by
      have h3 := lt_of_lt_of_le h2 h08
      rw [← Int.cast_abs] at h3
      have h4 : |k.1| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.mp h4
    exact hk (Prod.ext this h0)
  -- |k₂| ≤ Y^{0,2}
  have hk2Y : (|k.2| : ℝ) ≤ Y ^ (0.2 : ℝ) := by
    rw [abs_div, abs_of_pos hY0, div_lt_iff₀ hY0] at h1
    have e : Y ^ (-(0.8 : ℝ)) * Y = Y ^ (0.2 : ℝ) := by
      rw [← Real.rpow_add_one hY0.ne']; norm_num
    rw [e] at h1
    exact_mod_cast h1.le
  -- a condição diofantina com k = |k₂|
  have hk2pos : 1 ≤ |k.2| := Int.one_le_abs hk2
  rcases le_or_gt 0 k.2 with hsgn | hsgn
  · have hk2R : (k.2 : ℝ) ≤ Y ^ (0.2 : ℝ) := by
      have h5 := hk2Y
      rwa [abs_of_nonneg (show (0 : ℝ) ≤ k.2 by exact_mod_cast hsgn)] at h5
    have := hdio k.2 (by rwa [abs_of_nonneg hsgn] at hk2pos) hk2R (-k.1)
    rw [show (k.2 : ℝ) * α - ((-k.1 : ℤ) : ℝ) = k.1 + k.2 * α by push_cast; ring] at this
    linarith
  · have hk2R : ((-k.2 : ℤ) : ℝ) ≤ Y ^ (0.2 : ℝ) := by
      have h5 := hk2Y
      rw [abs_of_neg (show (k.2 : ℝ) < 0 by exact_mod_cast hsgn)] at h5
      push_cast
      exact h5
    have := hdio (-k.2) (by rw [abs_of_neg hsgn] at hk2pos; exact hk2pos) hk2R k.1
    rw [show ((-k.2 : ℤ) : ℝ) * α - (k.1 : ℝ) = -(k.1 + k.2 * α) by push_cast; ring,
      abs_neg] at this
    linarith

/-! ## 3. O vetor mais curto existe e é primitivo -/

theorem vetL_smul (Y α : ℝ) (c : ℤ) (k : ℤ × ℤ) :
    vetL Y α (c • k) = ((c : ℝ) * (vetL Y α k).1, (c : ℝ) * (vetL Y α k).2) := by
  unfold vetL
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  push_cast
  ext <;> simp <;> ring

theorem normaM_smul (Y α : ℝ) (c : ℤ) (k : ℤ × ℤ) :
    normaM (vetL Y α (c • k)) = |(c : ℝ)| * normaM (vetL Y α k) := by
  rw [vetL_smul]
  unfold normaM
  simp only [abs_mul]
  exact (mul_max_of_nonneg _ _ (abs_nonneg _)).symm

/-- O conjunto finito onde procurar o vetor mais curto. -/
noncomputable def candidatos (Y α : ℝ) : Finset (ℤ × ℤ) :=
  ((Finset.Icc (-⌈1 + |α| * Y⌉) ⌈1 + |α| * Y⌉) ×ˢ (Finset.Icc (-⌈Y⌉) ⌈Y⌉)).filter
    (fun k => k ≠ 0 ∧ normaM (vetL Y α k) ≤ Y ^ (-(1 / 2 : ℝ)))

theorem mem_candidatos {Y α : ℝ} (hY : 1 ≤ Y) {k : ℤ × ℤ} (hk : k ≠ 0)
    (hn : normaM (vetL Y α k) ≤ Y ^ (-(1 / 2 : ℝ))) : k ∈ candidatos Y α := by
  have hY0 : 0 < Y := by linarith
  have hs : Y ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY (by norm_num)
  unfold normaM vetL at hn
  have h1 : |(k.2 : ℝ) / Y| ≤ 1 := ((le_max_left _ _).trans hn).trans hs
  have h2 : |(k.1 : ℝ) + k.2 * α| ≤ 1 := ((le_max_right _ _).trans hn).trans hs
  rw [abs_div, abs_of_pos hY0, div_le_one hY0] at h1
  have hk2 : |(k.2 : ℝ)| ≤ Y := h1
  have hk1 : |(k.1 : ℝ)| ≤ 1 + |α| * Y := by
    have e : (k.1 : ℝ) = ((k.1 : ℝ) + k.2 * α) - k.2 * α := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have : |(k.2 : ℝ)| * |α| ≤ Y * |α| := mul_le_mul_of_nonneg_right hk2 (abs_nonneg _)
    linarith
  unfold candidatos
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc]
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, hk, ?_⟩
  · have := (abs_le.mp hk1).1
    have h3 : -(⌈1 + |α| * Y⌉ : ℝ) ≤ (k.1 : ℝ) := by linarith [Int.le_ceil (1 + |α| * Y)]
    exact_mod_cast h3
  · have := (abs_le.mp hk1).2
    have h3 : (k.1 : ℝ) ≤ (⌈1 + |α| * Y⌉ : ℝ) := by linarith [Int.le_ceil (1 + |α| * Y)]
    exact_mod_cast h3
  · have := (abs_le.mp hk2).1
    have h3 : -(⌈Y⌉ : ℝ) ≤ (k.2 : ℝ) := by linarith [Int.le_ceil Y]
    exact_mod_cast h3
  · have := (abs_le.mp hk2).2
    have h3 : (k.2 : ℝ) ≤ (⌈Y⌉ : ℝ) := by linarith [Int.le_ceil Y]
    exact_mod_cast h3
  · unfold normaM vetL; exact hn

/-- **O vetor mais curto**: existe `k₀ ≠ 0` de norma mínima entre os vetores não nulos. -/
theorem existe_minimo {Y : ℝ} (hY : 1 ≤ Y) (α : ℝ) :
    ∃ k₀ : ℤ × ℤ, k₀ ≠ 0 ∧ normaM (vetL Y α k₀) ≤ Y ^ (-(1 / 2 : ℝ)) ∧
      ∀ k : ℤ × ℤ, k ≠ 0 → normaM (vetL Y α k₀) ≤ normaM (vetL Y α k) := by
  obtain ⟨k₁, hk₁, hn₁⟩ := existe_curto hY α
  have hne : (candidatos Y α).Nonempty := ⟨k₁, mem_candidatos hY hk₁ hn₁⟩
  obtain ⟨k₀, hk₀, hmin⟩ := (candidatos Y α).exists_min_image (fun k => normaM (vetL Y α k)) hne
  have hk₀' := (Finset.mem_filter.mp hk₀).2
  refine ⟨k₀, hk₀'.1, hk₀'.2, fun k hk => ?_⟩
  by_cases hn : normaM (vetL Y α k) ≤ Y ^ (-(1 / 2 : ℝ))
  · exact hmin k (mem_candidatos hY hk hn)
  · push Not at hn
    exact hk₀'.2.trans hn.le

theorem minimo_primitivo {Y α : ℝ} {k₀ : ℤ × ℤ} (hk₀ : k₀ ≠ 0)
    (hpos : 0 < normaM (vetL Y α k₀))
    (hmin : ∀ k : ℤ × ℤ, k ≠ 0 → normaM (vetL Y α k₀) ≤ normaM (vetL Y α k)) :
    Int.gcd k₀.1 k₀.2 = 1 := by
  by_contra hg
  set g := Int.gcd k₀.1 k₀.2 with hgdef
  have hg0 : g ≠ 0 := by
    intro h0
    rw [hgdef, Int.gcd_eq_zero_iff] at h0
    exact hk₀ (Prod.ext h0.1 h0.2)
  have hg2 : 2 ≤ g := by omega
  obtain ⟨a, ha⟩ := Int.gcd_dvd_left k₀.1 k₀.2
  obtain ⟨b, hb⟩ := Int.gcd_dvd_right k₀.1 k₀.2
  have hk : k₀ = (g : ℤ) • (a, b) := by
    ext
    · simp only [Prod.smul_fst, smul_eq_mul]; rw [← hgdef] at ha; exact ha
    · simp only [Prod.smul_snd, smul_eq_mul]; rw [← hgdef] at hb; exact hb
  have hab : ((a, b) : ℤ × ℤ) ≠ 0 := by
    intro h0
    rw [h0, smul_zero] at hk
    exact hk₀ hk
  have h1 := hmin (a, b) hab
  have h2 : normaM (vetL Y α k₀) = (g : ℝ) * normaM (vetL Y α (a, b)) := by
    rw [hk, normaM_smul]
    congr 1
    rw [abs_of_nonneg (by positivity)]
    norm_cast
  have hg2r : (2 : ℝ) ≤ g := by exact_mod_cast hg2
  have hnn : 0 ≤ normaM (vetL Y α (a, b)) := by
    unfold normaM; exact (abs_nonneg _).trans (le_max_left _ _)
  nlinarith

/-! ## 4. A base reduzida e a caixa -/

theorem completa_base {k₀ : ℤ × ℤ} (hg : Int.gcd k₀.1 k₀.2 = 1) :
    ∃ k₂ : ℤ × ℤ, detZ k₀ k₂ = 1 := by
  have hc : IsCoprime k₀.1 k₀.2 := Int.isCoprime_iff_gcd_eq_one.mpr hg
  obtain ⟨u, v, huv⟩ := hc
  exact ⟨(-v, u), by unfold detZ; simp only; linear_combination huv⟩

theorem vetL_add_smul (Y α : ℝ) (k₂ k₀ : ℤ × ℤ) (t : ℤ) :
    vetL Y α (k₂ + t • k₀) = ((vetL Y α k₂).1 + t * (vetL Y α k₀).1,
      (vetL Y α k₂).2 + t * (vetL Y α k₀).2) := by
  have e1 : (k₂ + t • k₀).1 = k₂.1 + t * k₀.1 := rfl
  have e2 : (k₂ + t • k₀).2 = k₂.2 + t * k₀.2 := rfl
  unfold vetL
  rw [e1, e2]
  ext <;> simp only <;> push_cast <;> ring

/-- A coordenada oposta controlada pelo determinante (caso em que `|u₁| = λ`). -/
theorem coord_oposta_1 {u w : ℝ × ℝ} {lam d : ℝ} (hlam0 : 0 < lam) (hu1 : |u.1| = lam)
    (hu2 : |u.2| ≤ lam) (hdet : DetR u w = d) (hw1 : |w.1| ≤ lam / 2) :
    |w.2| ≤ (|d| + lam * (lam / 2)) / lam := by
  unfold DetR at hdet
  rw [le_div_iff₀ hlam0]
  have e : u.1 * w.2 = d + u.2 * w.1 := by linarith
  have h1 : |u.1| * |w.2| ≤ |d| + |u.2| * |w.1| := by
    rw [← abs_mul, e, ← abs_mul]; exact abs_add_le _ _
  rw [hu1] at h1
  have h2 : |u.2| * |w.1| ≤ lam * (lam / 2) := mul_le_mul hu2 hw1 (abs_nonneg _) hlam0.le
  linarith [mul_comm lam |w.2|]

/-- A coordenada oposta controlada pelo determinante (caso em que `|u₂| = λ`). -/
theorem coord_oposta_2 {u w : ℝ × ℝ} {lam d : ℝ} (hlam0 : 0 < lam) (hu2 : |u.2| = lam)
    (hu1 : |u.1| ≤ lam) (hdet : DetR u w = d) (hw2 : |w.2| ≤ lam / 2) :
    |w.1| ≤ (|d| + lam * (lam / 2)) / lam := by
  unfold DetR at hdet
  rw [le_div_iff₀ hlam0]
  have e : u.2 * w.1 = u.1 * w.2 - d := by linarith
  have h1 : |u.2| * |w.1| ≤ |u.1| * |w.2| + |d| := by
    rw [← abs_mul, e, ← abs_mul]; exact abs_sub _ _
  rw [hu2] at h1
  have h2 : |u.1| * |w.2| ≤ lam * (lam / 2) := mul_le_mul hu1 hw2 (abs_nonneg _) hlam0.le
  linarith [mul_comm lam |w.1|]

theorem cota_reduzida {Y lam : ℝ} (hY : 0 < Y) (hlam0 : 0 < lam) (hlam2 : lam ^ 2 ≤ 1 / Y) :
    (|-1 / Y| + lam * (lam / 2)) / lam ≤ 3 / (2 * Y * lam) ∧ lam / 2 ≤ 3 / (2 * Y * lam) := by
  have hYl : Y * lam ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hlam2 hY.le
    rwa [mul_one_div_cancel hY.ne'] at this
  rw [abs_div, abs_neg, abs_one, abs_of_pos hY]
  constructor
  · rw [div_le_div_iff₀ hlam0 (by positivity)]
    have e : (1 / Y + lam * (lam / 2)) * (2 * Y * lam) = 2 * lam + Y * lam ^ 2 * lam := by
      field_simp; try ring
    rw [e]
    nlinarith
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith

/-- **A base reduzida**: dados `k₀` de norma `λ > 0` com `λ² ≤ 1/Y` e `k₂` com `det(k₀, k₂) = 1`,
existe `k₂'` com `det(k₀, k₂') = 1` e norma `≤ 3/(2Yλ)`. -/
theorem base_reduzida {Y α : ℝ} (hY : 0 < Y) {k₀ k₂ : ℤ × ℤ} (hdet : detZ k₀ k₂ = 1)
    {lam : ℝ} (hlam : normaM (vetL Y α k₀) = lam) (hlam0 : 0 < lam) (hlam2 : lam ^ 2 ≤ 1 / Y) :
    ∃ k₂' : ℤ × ℤ, detZ k₀ k₂' = 1 ∧ normaM (vetL Y α k₂') ≤ 3 / (2 * Y * lam) := by
  have hD : ∀ t : ℤ, DetR (vetL Y α k₀) (vetL Y α (k₂ + t • k₀)) = -1 / Y := by
    intro t
    rw [detR_vetL hY.ne', show detZ (k₂ + t • k₀) k₀ = -1 by
      rw [detZ_anti, detZ_add_right, detZ_smul_right, detZ_self, hdet]; ring]
    push_cast; ring
  have hdetk : ∀ t : ℤ, detZ k₀ (k₂ + t • k₀) = 1 := by
    intro t; rw [detZ_add_right, detZ_smul_right, detZ_self, hdet]; ring
  obtain ⟨hc1, hc2⟩ := cota_reduzida hY hlam0 hlam2
  have hu1le : |(vetL Y α k₀).1| ≤ lam := by rw [← hlam]; unfold normaM; exact le_max_left _ _
  have hu2le : |(vetL Y α k₀).2| ≤ lam := by rw [← hlam]; unfold normaM; exact le_max_right _ _
  have hcase : |(vetL Y α k₀).1| = lam ∨ |(vetL Y α k₀).2| = lam := by
    rw [← hlam]; unfold normaM
    rcases le_total |(vetL Y α k₀).1| |(vetL Y α k₀).2| with h | h
    · right; rw [max_eq_right h]
    · left; rw [max_eq_left h]
  rcases hcase with h1 | h1
  · have hv10 : (vetL Y α k₀).1 ≠ 0 := by intro h0; rw [h0, abs_zero] at h1; linarith
    set t : ℤ := -round ((vetL Y α k₂).1 / (vetL Y α k₀).1) with ht
    refine ⟨k₂ + t • k₀, hdetk t, ?_⟩
    have hred : |(vetL Y α (k₂ + t • k₀)).1| ≤ lam / 2 := by
      rw [vetL_add_smul]
      simp only
      have e : (vetL Y α k₂).1 + (t : ℝ) * (vetL Y α k₀).1 =
          ((vetL Y α k₂).1 / (vetL Y α k₀).1 - round ((vetL Y α k₂).1 / (vetL Y α k₀).1)) *
            (vetL Y α k₀).1 := by
        rw [ht]; push_cast; field_simp; ring
      rw [e, abs_mul, h1]
      have := abs_sub_round ((vetL Y α k₂).1 / (vetL Y α k₀).1)
      nlinarith
    have hopp := coord_oposta_1 hlam0 h1 hu2le (hD t) hred
    unfold normaM
    exact max_le (hred.trans hc2) (hopp.trans hc1)
  · have hv20 : (vetL Y α k₀).2 ≠ 0 := by intro h0; rw [h0, abs_zero] at h1; linarith
    set t : ℤ := -round ((vetL Y α k₂).2 / (vetL Y α k₀).2) with ht
    refine ⟨k₂ + t • k₀, hdetk t, ?_⟩
    have hred : |(vetL Y α (k₂ + t • k₀)).2| ≤ lam / 2 := by
      rw [vetL_add_smul]
      simp only
      have e : (vetL Y α k₂).2 + (t : ℝ) * (vetL Y α k₀).2 =
          ((vetL Y α k₂).2 / (vetL Y α k₀).2 - round ((vetL Y α k₂).2 / (vetL Y α k₀).2)) *
            (vetL Y α k₀).2 := by
        rw [ht]; push_cast; field_simp; ring
      rw [e, abs_mul, h1]
      have := abs_sub_round ((vetL Y α k₂).2 / (vetL Y α k₀).2)
      nlinarith
    have hopp := coord_oposta_2 hlam0 h1 hu1le (hD t) hred
    unfold normaM
    exact max_le (hopp.trans hc1) (hred.trans hc2)

theorem normaM_nonneg (u : ℝ × ℝ) : 0 ≤ normaM u := by
  unfold normaM; exact (abs_nonneg _).trans (le_max_left _ _)

/-- **A caixa** ((4.43)–(4.44) de LWW): numa base reduzida `k₀, k₂'`, um ponto de norma `≤ c` tem
coordenadas `|det(k, k₂')| ≤ 3c/λ` e `|det(k₀, k)| ≤ 2cYλ`. -/
theorem coordenadas_caixa {Y α : ℝ} (hY : 0 < Y) {k₀ k₂ : ℤ × ℤ} {lam : ℝ}
    (hlam : normaM (vetL Y α k₀) = lam) (hlam0 : 0 < lam)
    (hk₂ : normaM (vetL Y α k₂) ≤ 3 / (2 * Y * lam)) {k : ℤ × ℤ} {c : ℝ}
    (hk : normaM (vetL Y α k) ≤ c) :
    |(detZ k k₂ : ℝ)| ≤ 3 * c / lam ∧ |(detZ k₀ k : ℝ)| ≤ 2 * c * Y * lam := by
  have hc : 0 ≤ c := (normaM_nonneg _).trans hk
  constructor
  · have h := abs_detR_le (vetL Y α k₂) (vetL Y α k)
    rw [detR_vetL hY.ne', abs_div, abs_of_pos hY, div_le_iff₀ hY] at h
    have h2 : 2 * normaM (vetL Y α k₂) * normaM (vetL Y α k) ≤ 2 * (3 / (2 * Y * lam)) * c :=
      mul_le_mul (mul_le_mul_of_nonneg_left hk₂ (by norm_num)) hk (normaM_nonneg _)
        (by positivity)
    have e : 2 * (3 / (2 * Y * lam)) * c * Y = 3 * c / lam := by field_simp; try ring
    nlinarith
  · have h := abs_detR_le (vetL Y α k) (vetL Y α k₀)
    rw [detR_vetL hY.ne', abs_div, abs_of_pos hY, div_le_iff₀ hY, hlam] at h
    have h2 : 2 * normaM (vetL Y α k) * lam ≤ 2 * c * lam :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) hlam0.le
    nlinarith

end H1Lichtman

#print axioms H1Lichtman.abs_detR_le
#print axioms H1Lichtman.existe_curto
#print axioms H1Lichtman.curto_grande
#print axioms H1Lichtman.existe_minimo
#print axioms H1Lichtman.minimo_primitivo
#print axioms H1Lichtman.base_reduzida
#print axioms H1Lichtman.coordenadas_caixa
