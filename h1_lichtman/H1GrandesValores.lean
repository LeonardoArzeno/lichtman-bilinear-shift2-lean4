/-
# Grandes valores do polinômio de primos e a divisão da integral   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo é a primeira estimativa de (5.6) em
  Lü–Wang–Wu (arXiv 2610.20242, Lema 5.2, (5.7)–(5.8); Lichtman (8.6)) e a divisão da integral de
  (5.16) entre intervalos onde o polinômio de primos é pequeno e os poucos onde é grande.

DEFINIÇÕES
  qpol S w t      = Σ_{p ∈ S} w(p) p^{−it}   (= dpol w S t).
  grandes P θ k₀ n = {k ∈ [k₀, k₀ + n) : |P(t)| ≥ θ para algum t ∈ [k, k + 1]}.
  cotaGV S R r θ T = 3·64·(θ/2R)^{−2r}·(1 + r log 2R)·(2(T + 1) + (2R)^r)·r!·(Σ_{p∈S} 1/p²)^r.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `cpow_nat`          : p^{−1−it} = p⁻¹·p^{−it}.
  * `qpol_eq_pdp`       : Σ_{p∈S} w(p) p^{−it} = 2R·P_S(t) com P_S o `primeDirichletPoly` do PaperLib e
                          f(p) = w(p)p/(2R).
  * `classe3`           : pontos c(k) ∈ [k, k + 1] de inteiros k ≡ j (mod 3) distintos distam ≥ 2.
  * `conta_grandes`     : S primos em (R, 2R], |w| ≤ 1, pontos c(k) ∈ [k, k + 1] (|k| ≤ T) com
                          |Σ w(p) p^{−ic(k)}| ≥ θ ⟹ #𝓘 ≤ cotaGV (PaperLib
                          `card_wellSpaced_primeDirichletPoly_largeValues_le`, em três classes mod 3).
  * `integral_dividido` : ∫_{k₀}^{k₀+n} |P|²|MN|² ≤ θ²∫|MN|² + Pm²Mm²·Σ_{k ∈ grandes} |N(c(k))|², com c(k)
                          um ponto de máximo de |N| em [k, k + 1].

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas; a contagem de grandes valores é teorema do PaperLib.
-/
import H1ValorMedio
import PaperLib.NumberTheory.Multiplicative.Pretentious.MatomakiRadziwillMoments
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

/-! ## 1. Ponte com o polinômio de primos do PaperLib -/

theorem cpow_nat {p : ℕ} (hp : 1 ≤ p) (t : ℝ) :
    (p : ℂ) ^ (-(1 : ℂ) - Complex.I * (t : ℂ)) = (1 / (p : ℂ)) * en p t := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [Complex.cpow_def_of_ne_zero hpc]
  have hlog : Complex.log (p : ℂ) = ((Real.log p : ℝ) : ℂ) := by
    have := Complex.ofReal_log hp0.le
    rw [this]; push_cast; rfl
  rw [hlog, en]
  rw [show ((Real.log p : ℝ) : ℂ) * (-(1 : ℂ) - Complex.I * (t : ℂ))
      = -((Real.log p : ℝ) : ℂ) + (-Complex.I * (t : ℂ) * ((Real.log p : ℝ) : ℂ)) by ring,
    Complex.exp_add]
  congr 1
  rw [Complex.exp_neg, ← Complex.ofReal_exp, Real.exp_log hp0, one_div]
  push_cast; rfl

/-- `Σ_{p ∈ S} w(p) p^{−it}`. -/
noncomputable def qpol (S : Finset ℕ) (w : ℕ → ℂ) (t : ℝ) : ℂ := ∑ p ∈ S, w p * en p t

theorem qpol_eq_pdp (S : Finset ℕ) (w : ℕ → ℂ) {R : ℕ} (hR : 1 ≤ R) (hS1 : ∀ p ∈ S, 1 ≤ p)
    (t : ℝ) :
    qpol S w t = (2 * R : ℂ) *
      Pretentious.primeDirichletPoly S (fun p => w p * (p : ℂ) / (2 * R)) t := by
  rw [Pretentious.primeDirichletPoly_def, mul_sum]
  unfold qpol
  refine sum_congr rfl fun p hp => ?_
  rw [cpow_nat (hS1 p hp)]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (show 0 < p from hS1 p hp).ne'
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hRr : (0 : ℝ) < 2 * R := by linarith
  have hR0 : (2 * R : ℂ) ≠ 0 := by exact_mod_cast hRr.ne'
  have hR0' : (R : ℂ) ≠ 0 := by
    have : (0 : ℝ) < R := by linarith
    exact_mod_cast this.ne'
  field_simp

/-! ## 2. Classes mod 3 -/

theorem classe3 (𝓘 : Finset ℤ) (c : ℤ → ℝ) (hc : ∀ k ∈ 𝓘, (k : ℝ) ≤ c k ∧ c k ≤ k + 1) (j : ℕ) :
    ∀ k ∈ 𝓘.filter (fun k => (k % 3).toNat = j), ∀ k' ∈ 𝓘.filter (fun k => (k % 3).toNat = j),
      k ≠ k' → 2 ≤ |c k - c k'| := by
  intro k hk k' hk' hne
  rw [mem_filter] at hk hk'
  have hkk : k % 3 = k' % 3 := by
    have a1 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
    have a2 := Int.emod_nonneg k' (by norm_num : (3 : ℤ) ≠ 0)
    have e1 : (k % 3).toNat = j := hk.2
    have e2 : (k' % 3).toNat = j := hk'.2
    omega
  have h3 : 3 ≤ k - k' ∨ 3 ≤ k' - k := by omega
  have hck := hc k hk.1
  have hck' := hc k' hk'.1
  rcases h3 with h | h
  · have : (3 : ℝ) ≤ (k : ℝ) - k' := by exact_mod_cast h
    rw [abs_of_nonneg (by linarith)]; linarith
  · have : (3 : ℝ) ≤ (k' : ℝ) - k := by exact_mod_cast h
    rw [abs_of_neg (by linarith)]; linarith

theorem card_classes (𝓘 : Finset ℤ) :
    𝓘.card = ∑ j ∈ range 3, (𝓘.filter (fun k => (k % 3).toNat = j)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun k => (k % 3).toNat) (t := range 3)]
  intro k _
  rw [mem_coe, mem_range]
  show (k % 3).toNat < 3
  have h1 := Int.emod_nonneg k (by norm_num : (3 : ℤ) ≠ 0)
  have h2 := Int.emod_lt_of_pos k (by norm_num : (0 : ℤ) < 3)
  omega

/-! ## 3. Contagem dos grandes valores -/

/-- A cota da contagem. -/
noncomputable def cotaGV (S : Finset ℕ) (R r : ℕ) (θ T : ℝ) : ℝ :=
  3 * (64 * (θ / (2 * R)) ^ (-(2 * r : ℤ)) * (1 + r * Real.log (2 * R)) *
    (2 * (T + 1) + (((2 * R) ^ r : ℕ) : ℝ)) * (r.factorial : ℝ) *
      (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r)

/-- **Contagem dos intervalos com polinômio de primos grande.** -/
theorem conta_grandes (S : Finset ℕ) (w : ℕ → ℂ) {R : ℕ} (hR : 1 ≤ R)
    (hSp : ∀ p ∈ S, p.Prime) (hSR : S ⊆ Ioc R (2 * R)) (hw : ∀ p ∈ S, ‖w p‖ ≤ 1)
    {r : ℕ} (hr : 1 ≤ r) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 ≤ T)
    (𝓘 : Finset ℤ) (h𝓘 : ∀ k ∈ 𝓘, |(k : ℝ)| ≤ T)
    (c : ℤ → ℝ) (hc : ∀ k ∈ 𝓘, (k : ℝ) ≤ c k ∧ c k ≤ k + 1)
    (hgr : ∀ k ∈ 𝓘, θ ≤ ‖qpol S w (c k)‖) :
    (𝓘.card : ℝ) ≤ cotaGV S R r θ T := by
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR0 : (0 : ℝ) < 2 * R := by linarith
  have hS1 : ∀ p ∈ S, 1 ≤ p := fun p hp => (hSp p hp).one_lt.le
  set f : ℕ → ℂ := fun p => w p * (p : ℂ) / (2 * R) with hf
  have hf1 : ∀ p ∈ S, ‖f p‖ ≤ 1 := by
    intro p hp
    have hpR : (p : ℝ) ≤ 2 * R := by
      have := (mem_Ioc.mp (hSR hp)).2
      exact_mod_cast this
    rw [hf, norm_div, norm_mul]
    have e1 : ‖(p : ℂ)‖ = p := Complex.norm_natCast p
    have e2 : ‖(2 * R : ℂ)‖ = 2 * R := by
      rw [show (2 * R : ℂ) = ((2 * R : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hR0]
    rw [e1, e2, div_le_one hR0]
    calc ‖w p‖ * p ≤ 1 * p := mul_le_mul_of_nonneg_right (hw p hp) (by positivity)
      _ ≤ 2 * R := by linarith
  set η := θ / (2 * R) with hη
  have hη0 : 0 < η := by positivity
  have hclasse : ∀ j ∈ range 3, ((𝓘.filter (fun k => (k % 3).toNat = j)).card : ℝ) ≤
      64 * η ^ (-(2 * r : ℤ)) * (1 + r * Real.log (2 * R)) *
        (2 * (T + 1) + (((2 * R) ^ r : ℕ) : ℝ)) * (r.factorial : ℝ) *
          (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r := by
    intro j _
    set C := 𝓘.filter (fun k => (k % 3).toNat = j) with hC
    have hsep := classe3 𝓘 c hc j
    have hinj : Set.InjOn c C := by
      intro k hk k' hk' h
      by_contra hne
      have := hsep k hk k' hk' hne
      rw [h, sub_self, abs_zero] at this; linarith
    rw [← card_image_of_injOn hinj]
    have hR' : 1 ≤ R := hR
    have := PaperLib.Pretentious.card_wellSpaced_primeDirichletPoly_largeValues_le S f R r (C.image c)
      hR' hr hη0 (by linarith : (1 : ℝ) ≤ T + 1) hSp hSR hf1 ?_ ?_ ?_
    · simpa using this
    · intro t ht
      rw [mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      have hkT := h𝓘 k (mem_filter.mp hk).1
      have hck := hc k (mem_filter.mp hk).1
      rw [abs_le] at hkT ⊢
      constructor <;> linarith
    · intro t₁ ht₁ t₂ ht₂ hne
      rw [mem_image] at ht₁ ht₂
      obtain ⟨k, hk, rfl⟩ := ht₁
      obtain ⟨k', hk', rfl⟩ := ht₂
      have hkk : k ≠ k' := by intro h; exact hne (by rw [h])
      have := hsep k hk k' hk' hkk
      linarith
    · intro t ht
      rw [mem_image] at ht
      obtain ⟨k, hk, rfl⟩ := ht
      have h1 := hgr k (mem_filter.mp hk).1
      rw [qpol_eq_pdp S w hR hS1, norm_mul] at h1
      have e2 : ‖(2 * R : ℂ)‖ = 2 * R := by
        rw [show (2 * R : ℂ) = ((2 * R : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hR0]
      rw [e2] at h1
      rw [hη, div_le_iff₀ hR0]
      linarith
  rw [card_classes 𝓘]
  push_cast
  calc ∑ j ∈ range 3, ((𝓘.filter (fun k => (k % 3).toNat = j)).card : ℝ)
      ≤ ∑ j ∈ range 3, (64 * η ^ (-(2 * r : ℤ)) * (1 + r * Real.log (2 * R)) *
          (2 * (T + 1) + (((2 * R) ^ r : ℕ) : ℝ)) * (r.factorial : ℝ) *
            (∑ p ∈ S, (1 : ℝ) / (p : ℝ) ^ 2) ^ r) := sum_le_sum hclasse
    _ = cotaGV S R r θ T := by
        rw [sum_const, card_range, nsmul_eq_mul, cotaGV, hη]; push_cast; ring

/-! ## 4. A divisão da integral -/

open Classical in
/-- Os intervalos unitários de `[k₀, k₀ + n)` onde `|P| ≥ θ` em algum ponto. -/
noncomputable def grandes (P : ℝ → ℂ) (θ : ℝ) (k₀ : ℤ) (n : ℕ) : Finset ℤ :=
  (Ico k₀ (k₀ + n)).filter (fun k => ∃ t ∈ Set.Icc (k : ℝ) (k + 1), θ ≤ ‖P t‖)

theorem existe_max {N : ℝ → ℂ} (hN : Continuous N) (k : ℤ) :
    ∃ c ∈ Set.Icc (k : ℝ) (k + 1), ∀ t ∈ Set.Icc (k : ℝ) (k + 1), ‖N t‖ ≤ ‖N c‖ := by
  obtain ⟨c, hc, hmax⟩ := (isCompact_Icc (a := (k : ℝ)) (b := k + 1)).exists_isMaxOn
    (Set.nonempty_Icc.mpr (by linarith)) (hN.norm.continuousOn)
  exact ⟨c, hc, fun t ht => hmax ht⟩

/-- **A divisão da integral** (prova de (5.16) em LWW). -/
theorem integral_dividido {P M N : ℝ → ℂ} (hP : Continuous P) (hM : Continuous M)
    (hN : Continuous N) (k₀ : ℤ) (n : ℕ) {θ Pm Mm : ℝ} (hθ : 0 ≤ θ)
    (hPm : ∀ t ∈ Set.Icc (k₀ : ℝ) (k₀ + n), ‖P t‖ ≤ Pm)
    (hMm : ∀ t ∈ Set.Icc (k₀ : ℝ) (k₀ + n), ‖M t‖ ≤ Mm) :
    ∃ c : ℤ → ℝ, (∀ k : ℤ, (k : ℝ) ≤ c k ∧ c k ≤ k + 1) ∧
      ∫ t in (k₀ : ℝ)..(k₀ + n), ‖P t‖ ^ 2 * ‖M t * N t‖ ^ 2
        ≤ θ ^ 2 * (∫ t in (k₀ : ℝ)..(k₀ + n), ‖M t * N t‖ ^ 2)
          + Pm ^ 2 * Mm ^ 2 * ∑ k ∈ grandes P θ k₀ n, ‖N (c k)‖ ^ 2 := by
  classical
  choose c hcI hcmax using existe_max hN
  refine ⟨c, fun k => hcI k, ?_⟩
  set F : ℝ → ℝ := fun t => ‖P t‖ ^ 2 * ‖M t * N t‖ ^ 2 with hF
  set G : ℝ → ℝ := fun t => ‖M t * N t‖ ^ 2 with hG
  have hFc : Continuous F := by rw [hF]; fun_prop
  have hGc : Continuous G := by rw [hG]; fun_prop
  set a : ℕ → ℝ := fun i => (k₀ : ℝ) + i with ha
  have hFsum : ∫ t in (k₀ : ℝ)..(k₀ + n), F t = ∑ i ∈ range n, ∫ t in a i..a (i + 1), F t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hFc.intervalIntegrable _ _)]
    simp [ha]
  have hGsum : ∫ t in (k₀ : ℝ)..(k₀ + n), ‖M t * N t‖ ^ 2
      = ∑ i ∈ range n, ∫ t in a i..a (i + 1), G t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _ => hGc.intervalIntegrable _ _)]
    simp [ha, hG]
  have hPm2 : 0 ≤ Pm := le_trans (norm_nonneg _) (hPm k₀ ⟨le_refl _, by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith⟩)
  have hMm2 : 0 ≤ Mm := le_trans (norm_nonneg _) (hMm k₀ ⟨le_refl _, by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith⟩)
  -- cada intervalo
  have hcada : ∀ i ∈ range n, ∫ t in a i..a (i + 1), F t
      ≤ θ ^ 2 * (∫ t in a i..a (i + 1), G t) +
        (if (k₀ + i : ℤ) ∈ grandes P θ k₀ n then Pm ^ 2 * Mm ^ 2 * ‖N (c (k₀ + i))‖ ^ 2 else 0) := by
    intro i hi
    rw [mem_range] at hi
    have hai : a (i + 1) = ((k₀ + i : ℤ) : ℝ) + 1 := by rw [ha]; push_cast; ring
    have hai0 : a i = ((k₀ + i : ℤ) : ℝ) := by rw [ha]; push_cast; ring
    have hle : a i ≤ a (i + 1) := by rw [hai, hai0]; linarith
    have hsub : ∀ t ∈ Set.Icc (a i) (a (i + 1)), t ∈ Set.Icc (k₀ : ℝ) (k₀ + n) := by
      intro t ht
      rw [hai0, hai] at ht
      have hi' : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hi
      push_cast at ht
      constructor <;> linarith [ht.1, ht.2]
    have hG0 : 0 ≤ ∫ t in a i..a (i + 1), G t :=
      intervalIntegral.integral_nonneg hle fun t _ => by rw [hG]; positivity
    by_cases hk : (k₀ + i : ℤ) ∈ grandes P θ k₀ n
    · simp only [hk, ↓reduceIte]
      have hbd : ∀ t ∈ Set.Icc (a i) (a (i + 1)),
          F t ≤ Pm ^ 2 * Mm ^ 2 * ‖N (c (k₀ + i))‖ ^ 2 := by
        intro t ht
        have h1 := hPm t (hsub t ht)
        have h2 := hMm t (hsub t ht)
        have ht' : t ∈ Set.Icc (((k₀ + i : ℤ) : ℝ)) (((k₀ + i : ℤ) : ℝ) + 1) := by
          rw [hai0, hai] at ht; exact ht
        have h3 := hcmax (k₀ + i) t ht'
        rw [hF]
        simp only
        rw [norm_mul, mul_pow]
        have a1 : ‖P t‖ ^ 2 ≤ Pm ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        have a2 : ‖M t‖ ^ 2 ≤ Mm ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        have a3 : ‖N t‖ ^ 2 ≤ ‖N (c (k₀ + i))‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
        calc ‖P t‖ ^ 2 * (‖M t‖ ^ 2 * ‖N t‖ ^ 2)
            ≤ Pm ^ 2 * (Mm ^ 2 * ‖N (c (k₀ + i))‖ ^ 2) := by gcongr
          _ = Pm ^ 2 * Mm ^ 2 * ‖N (c (k₀ + i))‖ ^ 2 := by ring
      have hint := intervalIntegral.integral_mono_on hle (hFc.intervalIntegrable (μ := volume) _ _)
        (continuous_const.intervalIntegrable (μ := volume) _ _) hbd
      rw [intervalIntegral.integral_const, smul_eq_mul, hai, hai0,
        show ((k₀ + i : ℤ) : ℝ) + 1 - ((k₀ + i : ℤ) : ℝ) = 1 by ring, one_mul] at hint
      have : 0 ≤ θ ^ 2 * ∫ t in a i..a (i + 1), G t := mul_nonneg (sq_nonneg _) hG0
      rw [hai, hai0] at this ⊢
      linarith
    · simp only [hk, ↓reduceIte, add_zero]
      have hpeq : ∀ t ∈ Set.Icc (a i) (a (i + 1)), ‖P t‖ < θ := by
        intro t ht
        by_contra hge
        push Not at hge
        apply hk
        unfold grandes
        rw [mem_filter, mem_Ico]
        refine ⟨⟨by omega, by omega⟩, t, ?_, hge⟩
        rw [hai0, hai] at ht; exact ht
      have hbd : ∀ t ∈ Set.Icc (a i) (a (i + 1)), F t ≤ θ ^ 2 * G t := by
        intro t ht
        rw [hF, hG]
        simp only
        have := pow_le_pow_left₀ (norm_nonneg _) (hpeq t ht).le 2
        exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
      have hint := intervalIntegral.integral_mono_on hle (hFc.intervalIntegrable (μ := volume) _ _)
        ((hGc.const_mul (θ ^ 2)).intervalIntegrable (μ := volume) _ _) hbd
      rwa [intervalIntegral.integral_const_mul] at hint
  -- a soma dos termos grandes
  have hbij : ∑ i ∈ range n, (if (k₀ + i : ℤ) ∈ grandes P θ k₀ n then
        Pm ^ 2 * Mm ^ 2 * ‖N (c (k₀ + i))‖ ^ 2 else 0)
      = ∑ k ∈ grandes P θ k₀ n, Pm ^ 2 * Mm ^ 2 * ‖N (c k)‖ ^ 2 := by
    rw [← sum_filter]
    apply sum_nbij' (fun i : ℕ => k₀ + (i : ℤ)) (fun k : ℤ => (k - k₀).toNat)
    · intro i hi
      rw [mem_filter] at hi
      exact hi.2
    · intro k hk
      have hk' := hk
      unfold grandes at hk'
      rw [mem_filter, mem_Ico] at hk'
      rw [mem_filter, mem_range]
      refine ⟨by omega, ?_⟩
      rw [show (k₀ + ((k - k₀).toNat : ℤ)) = k by omega]
      exact hk
    · intro i _
      simp
    · intro k hk
      unfold grandes at hk
      rw [mem_filter, mem_Ico] at hk
      omega
    · intro i _
      rfl
  have hfinal : ∑ i ∈ range n, ∫ t in a i..a (i + 1), F t
      ≤ θ ^ 2 * (∑ i ∈ range n, ∫ t in a i..a (i + 1), G t)
        + Pm ^ 2 * Mm ^ 2 * ∑ k ∈ grandes P θ k₀ n, ‖N (c k)‖ ^ 2 := by
    have h1 := sum_le_sum hcada
    rw [sum_add_distrib, hbij, ← mul_sum, ← mul_sum] at h1
    exact h1
  rw [hFsum]
  refine hfinal.trans (le_of_eq ?_)
  rw [hGsum]

end H1Lichtman

#print axioms H1Lichtman.qpol_eq_pdp
#print axioms H1Lichtman.conta_grandes
#print axioms H1Lichtman.integral_dividido
