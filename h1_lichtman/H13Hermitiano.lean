/-
# O operador T de (9.10) é hermitiano, tem suporte |det| < 18·D·Y, e o Lema 9.5 vale para A = GTG
#   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Este arquivo: as propriedades do núcleo de T (Lichtman,
  arXiv 2611.28392, (9.10)) que o Lema 9.5 usa, e o Lema 9.5 para A = GTG nos estados de escala D.

DEFINIÇÕES (O : DadosOp)
  Tmat Dd      : a matriz de T nos estados (subtipo de `estados Dd`).
  Amat bom Dd  : A = GTG, G = multiplicação pelo indicador de um predicado `bom` (os testes de bom
                 estado (9.15)–(9.16) entram depois; aqui `bom` é qualquer predicado).
  piV s        = (x, y) do estado s.

O QUE ESTÁ PROVADO
  * `conj_ee`, `Hmin_neg_swap` : H^min(−t; b, a) = conj H^min(t; a, b)  (Lichtman, após (10.1)).
  * `compat_simm` : uma transição compatível na posição l também é compatível no sentido inverso.
  * `termoT_simm`, `nucleo_simm`, `Tmat_herm`, `Amat_herm` : T e A são hermitianas.
  * `dvd_detN`, `nucleo_suporte` : T(s, s') ≠ 0 ⟹ |det(v, v')| < 18·D·Y  (|det/d| < 9Y pelo corte ψ₁,
        d < 2D).
  * `caixa_estados` : os estados estão na caixa X₁ ≤ x ≤ 16X₁, X₁ = D·Y·M, com v primitivo.
  * `lema95_estados` : (9.23) para A = GTG:
        ‖⟨f, A f⟩‖ ≤ ‖f‖^{2−1/R}·(F²·17(2K+1)·T_R)^{1/(2R)},  K = ⌈512·R·18·D·Y⌉,
    para todo f(s) = F(x, y) com ‖F‖ ≤ F.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas (Y > 0, D·Y·M > 0).

DE ONDE VÊM AS HIPÓTESES
  * são as de Lichtman (6.1)–(6.2) e (9.7).
-/
import H13Lema95
import H13Massa
import Mathlib.Tactic

open Finset Matrix

open scoped InnerProductSpace

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. A simetria de H^min -/

theorem conj_ee (x : ℝ) : (starRingEnd ℂ) (ee x) = ee (-x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

theorem Hmin_neg_swap (L A₀ Y : ℝ) (t a b : ℤ) :
    Hmin L A₀ Y (-t) b a = (starRingEnd ℂ) (Hmin L A₀ Y t a b) := by
  unfold Hmin
  have hf : fase (-t) b a = -fase t a b := by unfold fase; ring
  have hpsi : psi1 (((-t : ℤ) : ℝ) / Y) = psi1 ((t : ℝ) / Y) := by
    unfold psi1; push_cast; rw [neg_div, abs_neg]
  have hI : (∫ θ in (0 : ℝ)..1,
        (arcoMaior L A₀ Y)ᶜ.indicator (fun θ => ee (θ * ((-fase t a b : ℤ) : ℝ))) θ)
      = (starRingEnd ℂ) (∫ θ in (0 : ℝ)..1,
        (arcoMaior L A₀ Y)ᶜ.indicator (fun θ => ee (θ * ((fase t a b : ℤ) : ℝ))) θ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← integral_conj]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ (arcoMaior L A₀ Y)ᶜ
    · simp only [Set.indicator_of_mem hθ, conj_ee]
      congr 1
      push_cast
      ring
    · simp only [Set.indicator_of_notMem hθ, map_zero]
  rw [hf, hpsi, hI, map_mul, Complex.conj_ofReal]

namespace DadosOp

variable {O : DadosOp}

/-! ## 2. T é hermitiana -/

theorem compat_simm {l : O.J → Fin (O.nA + 1)} {t t' : O.J → Fin (O.nA + 1) → ℕ}
    (ht : t ∈ O.Tup (O.nA + 1)) (h : compat l t t') : compat l t' t := by
  obtain ⟨hd, hne⟩ := h
  refine ⟨hd.symm, fun i j heq => ?_⟩
  rcases Fin.eq_self_or_eq_succAbove (l i) j with hj | ⟨j', hj⟩
  · rw [hj] at heq
    exact hne i (l i) heq.symm
  · have h1 : t' i ((l i).succAbove j') = t i ((l i).succAbove j') :=
      congrFun (congrFun hd i) j'
    rw [hj, h1] at heq
    exact Fin.succAbove_ne (l i) j' ((mem_Tup.mp ht i).2 heq).symm

theorem dvd_detN {Dd : ℝ} {l : O.J → Fin (O.nA + 1)} {s s' : O.Est} (hs : s ∈ O.estados Dd)
    (hs' : s' ∈ O.estados Dd) (hd : dPos s'.2 l = dPos s.2 l) :
    (prodTup (dPos s.2 l) : ℤ) ∣ detN s.1 s'.1 := by
  obtain ⟨-, -, hdvs⟩ := mem_estados.mp hs
  obtain ⟨-, -, hdvs'⟩ := mem_estados.mp hs'
  have h1 : prodTup (dPos s.2 l) ∣ s.1.1 :=
    (Dvd.intro_left _ (prodTup_split s.2 l).symm).trans hdvs
  have h2 : prodTup (dPos s.2 l) ∣ s'.1.1 := by
    rw [← hd]; exact (Dvd.intro_left _ (prodTup_split s'.2 l).symm).trans hdvs'
  unfold detN
  apply dvd_sub
  · exact Dvd.dvd.mul_right (by exact_mod_cast h1) _
  · exact Dvd.dvd.mul_left (by exact_mod_cast h2) _

theorem termoT_simm (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) {s s' : O.Est} (hs : s ∈ O.estados Dd)
    (hs' : s' ∈ O.estados Dd) :
    O.termoT Dd l s' s = (starRingEnd ℂ) (O.termoT Dd l s s') := by
  obtain ⟨-, hts, -⟩ := mem_estados.mp hs
  obtain ⟨-, hts', -⟩ := mem_estados.mp hs'
  unfold termoT
  by_cases hc : compat l s.2 s'.2
  · have hc' := compat_simm hts hc
    have hd : dPos s'.2 l = dPos s.2 l := hc.1
    by_cases hr : Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧ (prodTup (dPos s.2 l) : ℝ) < 2 * Dd
    · rw [if_pos ⟨hc', by rw [hd]; exact hr.1, by rw [hd]; exact hr.2⟩, if_pos ⟨hc, hr.1, hr.2⟩]
      have hp : O.pesoT Dd l s' s = O.pesoT Dd l s s' := by
        unfold pesoT; rw [hd]; ring
      have hdiv := dvd_detN hs hs' hd
      have ht : detN s'.1 s.1 / (prodTup (dPos s'.2 l) : ℤ)
          = -(detN s.1 s'.1 / (prodTup (dPos s.2 l) : ℤ)) := by
        rw [hd, show detN s'.1 s.1 = -detN s.1 s'.1 by unfold detN; ring,
          Int.neg_ediv_of_dvd hdiv]
      rw [hp, ht, Hmin_neg_swap, map_mul, Complex.conj_ofReal]
    · rw [if_neg (fun h => hr ⟨by rw [← hd]; exact h.2.1, by rw [← hd]; exact h.2.2⟩),
        if_neg (fun h => hr h.2), map_zero]
  · have hc2 : ¬ compat l s'.2 s.2 := fun h => hc (compat_simm hts' h)
    rw [if_neg (fun h => hc2 h.1), if_neg (fun h => hc h.1), map_zero]

theorem nucleo_simm (Dd : ℝ) {s s' : O.Est} (hs : s ∈ O.estados Dd) (hs' : s' ∈ O.estados Dd) :
    O.nucleo Dd s' s = (starRingEnd ℂ) (O.nucleo Dd s s') := by
  unfold nucleo
  rw [map_mul, Complex.conj_ofReal, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun l _ => termoT_simm Dd l hs hs'

variable (O)

/-- A matriz de `T` nos estados de escala `Dd`. -/
noncomputable def Tmat (Dd : ℝ) : Matrix (O.estados Dd) (O.estados Dd) ℂ :=
  fun s s' => O.nucleo Dd s.1 s'.1

open Classical in
/-- `A = GTG`, com `G` a multiplicação pelo indicador de `bom`. -/
noncomputable def Amat (bom : O.Est → Prop) (Dd : ℝ) : Matrix (O.estados Dd) (O.estados Dd) ℂ :=
  fun s s' => (if bom s.1 then (1 : ℂ) else 0) * O.nucleo Dd s.1 s'.1 *
    (if bom s'.1 then (1 : ℂ) else 0)

/-- O vetor `v = (x, y)` de um estado. -/
def piV (Dd : ℝ) : O.estados Dd → ℕ × ℕ := fun s => s.1.1

variable {O}

theorem Tmat_herm (Dd : ℝ) : star (O.Tmat Dd) = O.Tmat Dd := by
  ext s s'
  rw [Matrix.star_apply]
  unfold Tmat
  rw [nucleo_simm Dd s'.2 s.2]
  rfl

theorem Amat_herm (bom : O.Est → Prop) (Dd : ℝ) : star (O.Amat bom Dd) = O.Amat bom Dd := by
  ext s s'
  rw [Matrix.star_apply]
  unfold Amat
  rw [nucleo_simm Dd s'.2 s.2]
  by_cases h1 : bom s.1 <;> by_cases h2 : bom s'.1 <;> simp [h1, h2, mul_comm]

/-! ## 3. Suporte -/

theorem nucleo_suporte (Dd : ℝ) (hY : 0 < O.Y) {s s' : O.Est} (hs : s ∈ O.estados Dd)
    (hs' : s' ∈ O.estados Dd) (h : O.nucleo Dd s s' ≠ 0) :
    |(detN s.1 s'.1 : ℝ)| < 18 * Dd * O.Y := by
  unfold nucleo at h
  have h2 : ∑ l, O.termoT Dd l s s' ≠ 0 := right_ne_zero_of_mul h
  obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  unfold termoT at hl
  by_cases hc : compat l s.2 s'.2 ∧ Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧
      (prodTup (dPos s.2 l) : ℝ) < 2 * Dd
  · rw [if_pos hc] at hl
    have hH := right_ne_zero_of_mul hl
    have h9 := abs_lt_de_Hmin hY hH
    have hdiv := dvd_detN hs hs' hc.1.1
    set d := prodTup (dPos s.2 l) with hddef
    set q := detN s.1 s'.1 / (d : ℤ) with hq
    have hdet : (detN s.1 s'.1 : ℝ) = (d : ℝ) * (q : ℝ) := by
      have e := Int.mul_ediv_cancel' hdiv
      rw [hq]
      exact_mod_cast e.symm
    rw [hdet, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hd2 : (d : ℝ) < 2 * Dd := hc.2.2
    have hq0 := abs_nonneg (q : ℝ)
    nlinarith [mul_nonneg hd0 (by linarith : (0 : ℝ) ≤ 9 * O.Y - |(q : ℝ)|)]
  · rw [if_neg hc] at hl
    exact absurd rfl hl

theorem caixa_estados (Dd : ℝ) (hX : 0 < Dd * O.Y * O.M) :
    CaixaV (O.piV Dd) (Dd * O.Y * O.M) := by
  refine ⟨hX, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · obtain ⟨⟨hx, -, -⟩, -, -⟩ := mem_estados.mp s.2
    have := (Finset.mem_Icc.mp hx).1
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  · obtain ⟨⟨hx, -, -⟩, -, -⟩ := mem_estados.mp s.2
    have := (Finset.mem_Icc.mp hx).2
    exact (by exact_mod_cast this : ((s.1.1.1 : ℕ) : ℝ) ≤ (⌊16 * Dd * O.Y * O.M⌋₊ : ℝ)).trans
      ((Nat.floor_le (by linarith)).trans (by linarith))
  · obtain ⟨⟨-, -, hcop⟩, -, -⟩ := mem_estados.mp s.2
    exact hcop

/-! ## 4. O Lema 9.5 para A = GTG -/

/-- **Lema 9.5 de Lichtman** para `A = GTG` nos estados de escala `Dd`. -/
theorem lema95_estados (bom : O.Est → Prop) (Dd : ℝ) (hY : 0 < O.Y) (hX : 0 < Dd * O.Y * O.M)
    (F : ℕ × ℕ → ℂ) {Fm : ℝ} (hF : ∀ v, ‖F v‖ ≤ Fm) {R : ℕ} (hR : 1 ≤ R) :
    ‖⟪fV (O.piV Dd) F, Matrix.toEuclideanCLM (n := O.estados Dd) (𝕜 := ℂ) (O.Amat bom Dd)
        (fV (O.piV Dd) F)⟫_ℂ‖
      ≤ ‖fV (O.piV Dd) F‖ ^ (2 - 1 / (R : ℝ)) *
        (Fm ^ 2 * (((2 * ⌈512 * (R : ℝ) * (18 * Dd * O.Y)⌉₊ + 1) * 17 : ℕ) : ℝ) *
          TRsoma (O.piV Dd) (O.Amat bom Dd) R) ^ (1 / (2 * (R : ℝ))) := by
  refine lema95 (O.Amat bom Dd) (Amat_herm bom Dd) (caixa_estados Dd hX) ?_ F hF hR
  intro s t hst
  have hn : O.nucleo Dd s.1 t.1 ≠ 0 := by
    intro h0; apply hst; unfold Amat; rw [h0]; ring
  exact (nucleo_suporte Dd hY s.2 t.2 hn).le

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.Hmin_neg_swap
#print axioms H1Lichtman.DadosOp.Tmat_herm
#print axioms H1Lichtman.DadosOp.nucleo_suporte
#print axioms H1Lichtman.DadosOp.lema95_estados
