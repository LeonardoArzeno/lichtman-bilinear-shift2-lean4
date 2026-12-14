/-
# Uma partição diádica da unidade suave   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). A Proposição 8.2 usa que o peso η da seção 6
  (Lichtman (6.9)) é suave; este arquivo constrói um η₀ explícito com `ParticaoUnidade η₀` e
  constante de Lipschitz finita.

DEFINIÇÕES
  eta0 t = S(log₂ t) − S(log₂ t − 1) para t > 0, e 0 para t ≤ 0;  S = `Real.smoothTransition`.

O QUE ESTÁ PROVADO (sem hipótese)
  * `eta0_nonneg`, `eta0_suporte` : 0 ≤ η₀, e η₀(t) ≠ 0 ⟹ 1 < t < 4.
  * `eta0_particao`               : `ParticaoUnidade eta0` (Σ_j η₀(a/2^j) = 1 para a > 0).
  * `eta0_le_um`                  : η₀ ≤ 1.
  * `lip_eta0`                    : existe Lη ≥ 0 com |η₀(a) − η₀(b)| ≤ Lη|a − b|.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses.
-/
import H1Celulas
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- `y(t) = log₂ t`. -/
noncomputable def lg2 (t : ℝ) : ℝ := Real.log t / Real.log 2

/-- **O peso η₀.** -/
noncomputable def eta0 (t : ℝ) : ℝ :=
  if 0 < t then Real.smoothTransition (lg2 t) - Real.smoothTransition (lg2 t - 1) else 0

theorem lg2_div_zpow {a : ℝ} (ha : 0 < a) (j : ℤ) : lg2 (a / 2 ^ j) = lg2 a - j := by
  unfold lg2
  have h2 : Real.log 2 ≠ 0 := by positivity
  rw [Real.log_div ha.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow]
  field_simp

theorem eta0_nonneg (t : ℝ) : 0 ≤ eta0 t := by
  unfold eta0
  split_ifs
  · have := Real.smoothTransition.monotone (show lg2 t - 1 ≤ lg2 t by linarith)
    linarith
  · exact le_refl 0

theorem eta0_le_um (t : ℝ) : eta0 t ≤ 1 := by
  unfold eta0
  split_ifs
  · have h1 := Real.smoothTransition.le_one (lg2 t)
    have h2 := Real.smoothTransition.nonneg (lg2 t - 1)
    linarith
  · norm_num

theorem eta0_zero_baixo {t : ℝ} (ht : t ≤ 1) : eta0 t = 0 := by
  unfold eta0
  split_ifs with h
  · have hl : lg2 t ≤ 0 := by
      unfold lg2
      exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos h.le ht) (Real.log_nonneg (by norm_num))
    rw [Real.smoothTransition.zero_of_nonpos hl, Real.smoothTransition.zero_of_nonpos (by linarith)]
    norm_num
  · rfl

theorem eta0_zero_alto {t : ℝ} (ht : 4 ≤ t) : eta0 t = 0 := by
  unfold eta0
  have hpos : 0 < t := by linarith
  rw [if_pos hpos]
  have hl : 2 ≤ lg2 t := by
    unfold lg2
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
    have := Real.log_le_log (by norm_num) ht
    linarith
  rw [Real.smoothTransition.one_of_one_le (by linarith), Real.smoothTransition.one_of_one_le (by linarith)]
  norm_num

theorem eta0_suporte {t : ℝ} (h : eta0 t ≠ 0) : 1 < t ∧ t < 4 := by
  constructor
  · by_contra h1; push Not at h1; exact h (eta0_zero_baixo h1)
  · by_contra h1; push Not at h1; exact h (eta0_zero_alto h1)

theorem eta0_particao : ParticaoUnidade eta0 := by
  refine ⟨eta0_nonneg, fun t ht => ⟨(eta0_suporte ht).1.le, (eta0_suporte ht).2.le⟩, ?_⟩
  intro a ha s hs
  set y := lg2 a with hy
  have hterm : ∀ j : ℤ, eta0 (a / 2 ^ j)
      = Real.smoothTransition (y - j) - Real.smoothTransition (y - j - 1) := by
    intro j
    unfold eta0
    rw [if_pos (by positivity), lg2_div_zpow ha]
  set I0 : Finset ℤ := {⌊y⌋ - 2, ⌊y⌋ - 1, ⌊y⌋} with hI0
  -- fora de I0 o termo é zero
  have hfora : ∀ j : ℤ, j ∉ I0 → eta0 (a / 2 ^ j) = 0 := by
    intro j hj
    by_contra hne
    have hsup := eta0_suporte hne
    have h1 : 0 < y - j := by
      have := hsup.1
      have hlg : 0 < lg2 (a / 2 ^ j) := by
        unfold lg2
        exact div_pos (Real.log_pos this) (Real.log_pos (by norm_num))
      rw [lg2_div_zpow ha] at hlg; linarith
    have h2 : y - j < 2 := by
      have := hsup.2
      have hlg : lg2 (a / 2 ^ j) < 2 := by
        unfold lg2
        rw [div_lt_iff₀ (Real.log_pos (by norm_num))]
        have e : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
        have := Real.log_lt_log (by positivity) this
        linarith
      rw [lg2_div_zpow ha] at hlg; linarith
    have hf1 := Int.floor_le y
    have hf2 := Int.lt_floor_add_one y
    have hj1 : ⌊y⌋ - 2 ≤ j := by
      have : (⌊y⌋ : ℝ) - 2 < j + 1 := by linarith
      have : ⌊y⌋ - 2 < j + 1 := by exact_mod_cast this
      omega
    have hj2 : j ≤ ⌊y⌋ := by
      have : (j : ℝ) < ⌊y⌋ + 1 := by linarith
      have : j < ⌊y⌋ + 1 := by exact_mod_cast this
      omega
    apply hj
    rw [hI0]
    simp only [mem_insert, mem_singleton]
    omega
  have e1 : ∑ j ∈ s, eta0 (a / 2 ^ j) = ∑ j ∈ s ∪ I0, eta0 (a / 2 ^ j) :=
    sum_subset subset_union_left (fun j _ hj => hs j hj)
  have e2 : ∑ j ∈ I0, eta0 (a / 2 ^ j) = ∑ j ∈ s ∪ I0, eta0 (a / 2 ^ j) :=
    sum_subset subset_union_right (fun j _ hj => hfora j hj)
  rw [e1, ← e2, hI0]
  have hne1 : ⌊y⌋ - 2 ∉ ({⌊y⌋ - 1, ⌊y⌋} : Finset ℤ) := by
    simp only [mem_insert, mem_singleton]; omega
  have hne2 : ⌊y⌋ - 1 ∉ ({⌊y⌋} : Finset ℤ) := by
    simp only [mem_singleton]; omega
  rw [sum_insert hne1, sum_insert hne2, sum_singleton, hterm, hterm, hterm]
  push_cast
  have hf1 := Int.floor_le y
  have hf2 := Int.lt_floor_add_one y
  have v1 : Real.smoothTransition (y - ((⌊y⌋ : ℝ) - 2)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have v2 : Real.smoothTransition (y - ((⌊y⌋ : ℝ) - 2) - 1)
      = Real.smoothTransition (y - ((⌊y⌋ : ℝ) - 1)) := by congr 1; ring
  have v3 : Real.smoothTransition (y - ((⌊y⌋ : ℝ) - 1) - 1)
      = Real.smoothTransition (y - (⌊y⌋ : ℝ)) := by congr 1; ring
  have v4 : Real.smoothTransition (y - (⌊y⌋ : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [v1, v2, v3, v4]
  ring

/-! ## Lipschitz -/

theorem eta0_local_zero {t : ℝ} (ht : t < 1) : eta0 =ᶠ[nhds t] fun _ => (0 : ℝ) := by
  have h : Set.Iio (1 : ℝ) ∈ nhds t := Iio_mem_nhds ht
  filter_upwards [h] with s hs
  exact eta0_zero_baixo (le_of_lt hs)

theorem eta0_local_pos {t : ℝ} (ht : 0 < t) :
    eta0 =ᶠ[nhds t] fun s => Real.smoothTransition (Real.log s / Real.log 2)
      - Real.smoothTransition (Real.log s / Real.log 2 - 1) := by
  have h : Set.Ioi (0 : ℝ) ∈ nhds t := Ioi_mem_nhds ht
  filter_upwards [h] with s hs
  have hs' : 0 < s := hs
  unfold eta0 lg2
  rw [if_pos hs']

theorem contDiff_eta0 {n : ℕ∞} : ContDiff ℝ n eta0 := by
  rw [contDiff_iff_contDiffAt]
  intro t
  rcases lt_or_ge t 1 with h | h
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (eta0_local_zero h)
  · have hpos : 0 < t := by linarith
    refine ContDiffAt.congr_of_eventuallyEq ?_ (eta0_local_pos hpos)
    have hlog : ContDiffAt ℝ n (fun s => Real.log s / Real.log 2) t :=
      (Real.contDiffAt_log.mpr hpos.ne').div_const _
    exact (Real.smoothTransition.contDiffAt.comp t hlog).sub
      (Real.smoothTransition.contDiffAt.comp t (hlog.sub contDiffAt_const))

theorem eta0_suporte_compacto : HasCompactSupport eta0 := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (1 : ℝ)) (b := 4)) ?_
  intro t ht
  by_contra hne
  have := eta0_suporte hne
  exact ht ⟨this.1.le, this.2.le⟩

theorem lip_eta0 : ∃ Lη : ℝ, 0 ≤ Lη ∧ ∀ a b : ℝ, |eta0 a - eta0 b| ≤ Lη * |a - b| := by
  have hc : Continuous (deriv eta0) := (contDiff_eta0 (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv eta0) := eta0_suporte_compacto.deriv
  obtain ⟨B, hB⟩ := (hc.norm).bddAbove_range_of_hasCompactSupport hs.norm
  have hB' : ∀ x, ‖deriv eta0 x‖ ≤ B := fun x => hB ⟨x, rfl⟩
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB' 0)
  refine ⟨B, hB0, fun a b => ?_⟩
  have hd : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ eta0 x :=
    fun x _ => (contDiff_eta0 (n := 1)).differentiable (by norm_num) x
  have := Convex.norm_image_sub_le_of_norm_deriv_le hd (fun x _ => hB' x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

end H1Lichtman

#print axioms H1Lichtman.eta0_particao
#print axioms H1Lichtman.lip_eta0
