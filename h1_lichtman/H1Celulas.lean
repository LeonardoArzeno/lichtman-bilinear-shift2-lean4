/-
# Aproximação do núcleo dentro de uma célula multiplicativa   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Na rota escolhida para os arcos maiores, o núcleo
  Φ_ω((u − u')/Y) = Φ_ω(X(w − w')), w = u/(YX), é trocado dentro de uma célula (w ∈ [w_c, w_c(1 + 4ε)])
  por Φ_ω(w_c·X·(log u − log u')), que se separa por Fourier. Este arquivo dá as constantes de
  Lipschitz, o erro dessa troca e a contagem dos pares que entram no erro.

DEFINIÇÕES
  janelaL a b Y k l = 1 se |b k − a l| ≤ 288Y, 0 senão.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `lip_psi1`     : existe Lψ ≥ 0 com |ψ₁(a) − ψ₁(b)| ≤ Lψ|a − b|.
  * `lip_ee`       : |e(a) − e(b)| ≤ 2π|a − b|.
  * `lip_Phi`      : |Φ_ω(a) − Φ_ω(b)| ≤ (Lψ + 2π|ω|)|a − b|.
  * `Phi_fora`     : |v| ≥ 9 ⟹ Φ_ω(v) = 0.
  * `nucleo_aprox` : X ≥ 18, 1 ≤ w, w' ≤ 16, w_c ≥ 1, w_c ≤ w ≤ w_c(1 + 4ε), σ = X(log w − log w'):
                     |Φ_ω(X(w − w')) − Φ_ω(w_c σ)| ≤ (Lψ + 2π|ω|)(576ε + 1296/X), e a diferença é zero
                     se |X(w − w')| ≥ 9 e |w_c σ| ≥ 9.
  * `conta_larga`  : Σ_{P,P'} [|b·mn − a·rs| ≤ 288Y] ≤ 608·K(1 + log K)³ (Y ≤ a, b; mn, rs ∈ [1, K]).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1Separacao
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. Constantes de Lipschitz -/

theorem psi1_suporte : HasCompactSupport psi1 := by
  refine HasCompactSupport.intro (isCompact_Icc (a := (-9 : ℝ)) (b := 9)) ?_
  intro x hx
  have h9 : 9 ≤ |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact psi1_eq_zero h9

theorem lip_psi1 : ∃ Lψ : ℝ, 0 ≤ Lψ ∧ ∀ a b : ℝ, |psi1 a - psi1 b| ≤ Lψ * |a - b| := by
  have hc : Continuous (deriv psi1) := (contDiff_psi1 (n := 1)).continuous_deriv le_rfl
  have hs : HasCompactSupport (deriv psi1) := psi1_suporte.deriv
  obtain ⟨B, hB⟩ := (hc.norm).bddAbove_range_of_hasCompactSupport hs.norm
  have hB' : ∀ x, ‖deriv psi1 x‖ ≤ B := fun x => hB ⟨x, rfl⟩
  have hB0 : 0 ≤ B := le_trans (norm_nonneg _) (hB' 0)
  refine ⟨B, hB0, fun a b => ?_⟩
  have hd : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ psi1 x :=
    fun x _ => (contDiff_psi1 (n := 1)).differentiable (by norm_num) x
  have := Convex.norm_image_sub_le_of_norm_deriv_le hd (fun x _ => hB' x) convex_univ
    (Set.mem_univ b) (Set.mem_univ a)
  simpa [Real.norm_eq_abs] using this

theorem lip_ee (a b : ℝ) : ‖ee a - ee b‖ ≤ 2 * Real.pi * |a - b| := by
  have e : ee a - ee b = ee b * (Complex.exp (Complex.I * ((2 * Real.pi * (a - b) : ℝ) : ℂ)) - 1) := by
    unfold ee
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast; ring
  rw [e, norm_mul, norm_ee, one_mul]
  refine (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (le_of_eq ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]

theorem lip_Phi {Lψ : ℝ} (hL : ∀ a b : ℝ, |psi1 a - psi1 b| ≤ Lψ * |a - b|) (ω a b : ℝ) :
    ‖Phi ω a - Phi ω b‖ ≤ (Lψ + 2 * Real.pi * |ω|) * |a - b| := by
  unfold Phi
  have e : (psi1 a : ℂ) * ee (ω * a) - (psi1 b : ℂ) * ee (ω * b)
      = ((psi1 a - psi1 b : ℝ) : ℂ) * ee (ω * a) + (psi1 b : ℂ) * (ee (ω * a) - ee (ω * b)) := by
    push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h1 := hL a b
  have h2 := lip_ee (ω * a) (ω * b)
  have h3 : ‖(psi1 b : ℂ)‖ ≤ 1 := norm_psi1_le b
  have h4 : |ω * a - ω * b| = |ω| * |a - b| := by rw [← mul_sub, abs_mul]
  rw [h4] at h2
  have h5 : ‖(psi1 b : ℂ)‖ * ‖ee (ω * a) - ee (ω * b)‖ ≤ 1 * (2 * Real.pi * (|ω| * |a - b|)) :=
    mul_le_mul h3 h2 (norm_nonneg _) zero_le_one
  nlinarith [abs_nonneg (a - b)]

theorem Phi_fora (ω : ℝ) {v : ℝ} (hv : 9 ≤ |v|) : Phi ω v = 0 := by
  unfold Phi; rw [psi1_eq_zero hv]; simp

/-! ## 2. O erro da troca do núcleo -/

theorem log_dif_le {w w' : ℝ} (hw : 1 ≤ w) (hw' : 1 ≤ w') :
    |Real.log w - Real.log w'| ≤ |w - w'| := by
  have hw0 : 0 < w := by linarith
  have hw0' : 0 < w' := by linarith
  rw [abs_le]
  constructor
  · -- log w' − log w ≤ w'/w − 1 ≤ |w − w'|
    have h := Real.log_le_sub_one_of_pos (show 0 < w' / w by positivity)
    rw [Real.log_div hw0'.ne' hw0.ne'] at h
    have : w' / w - 1 ≤ |w - w'| := by
      rw [div_sub_one hw0.ne', div_le_iff₀ hw0]
      have := neg_abs_le (w - w')
      nlinarith [abs_nonneg (w - w')]
    linarith
  · have h := Real.log_le_sub_one_of_pos (show 0 < w / w' by positivity)
    rw [Real.log_div hw0.ne' hw0'.ne'] at h
    have : w / w' - 1 ≤ |w - w'| := by
      rw [div_sub_one hw0'.ne', div_le_iff₀ hw0']
      have := le_abs_self (w - w')
      nlinarith [abs_nonneg (w - w')]
    linarith

/-- **O erro da troca do núcleo** numa célula. -/
theorem nucleo_aprox {Lψ : ℝ} (hL0 : 0 ≤ Lψ) (hL : ∀ a b : ℝ, |psi1 a - psi1 b| ≤ Lψ * |a - b|)
    (ω : ℝ) {X w w' wc ε : ℝ} (hX : 18 ≤ X) (hε : 0 ≤ ε) (hw : 1 ≤ w) (hw' : 1 ≤ w')
    (hw16 : w ≤ 16) (hwc1 : 1 ≤ wc) (hwc : wc ≤ w) (hwc2 : w ≤ wc * (1 + 4 * ε)) :
    ‖Phi ω (X * (w - w')) - Phi ω (wc * (X * (Real.log w - Real.log w')))‖
      ≤ (Lψ + 2 * Real.pi * |ω|) * (576 * ε + 1296 / X) := by
  have hX0 : 0 < X := by linarith
  have hLω : 0 ≤ Lψ + 2 * Real.pi * |ω| := by positivity
  set d := Real.log w - Real.log w' with hd
  set σ := X * d with hσ
  by_cases hcase : 9 ≤ |X * (w - w')| ∧ 9 ≤ |wc * σ|
  · rw [Phi_fora ω hcase.1, Phi_fora ω hcase.2, sub_self, norm_zero]
    positivity
  · -- |σ| ≤ 9
    have hσ9 : |σ| ≤ 9 := by
      rcases not_and_or.mp hcase with h | h
      · push Not at h
        have h1 : |w - w'| ≤ 9 / X := by
          rw [abs_mul, abs_of_pos hX0] at h
          rw [le_div_iff₀ hX0]; linarith
        have h2 := log_dif_le hw hw'
        rw [hσ, abs_mul, abs_of_pos hX0]
        have : |d| ≤ 9 / X := h2.trans h1
        calc X * |d| ≤ X * (9 / X) := mul_le_mul_of_nonneg_left this hX0.le
          _ = 9 := by field_simp
      · push Not at h
        rw [abs_mul, abs_of_pos (by linarith : (0 : ℝ) < wc)] at h
        have : |σ| ≤ wc * |σ| := le_mul_of_one_le_left (abs_nonneg _) hwc1
        linarith
    have hd9 : |d| ≤ 9 / X := by
      rw [le_div_iff₀ hX0]
      have : |σ| = X * |d| := by rw [hσ, abs_mul, abs_of_pos hX0]
      linarith
    have hd1 : |d| ≤ 1 / 2 := hd9.trans (by rw [div_le_iff₀ hX0]; linarith)
    -- w' = w·e^{−d}
    have hw' : w' = w * Real.exp (-d) := by
      rw [hd, neg_sub, Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith)]
      field_simp
    have hT : |Real.exp (-d) - 1 - (-d)| ≤ (-d) ^ 2 :=
      Real.abs_exp_sub_one_sub_id_le (by rw [abs_neg]; linarith)
    -- |X(w − w') − wσ| ≤ 1296/X
    have hA : |X * (w - w') - w * σ| ≤ 1296 / X := by
      have e : X * (w - w') - w * σ = -(X * w) * (Real.exp (-d) - 1 - (-d)) := by
        rw [hw', hσ]; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < X * w)]
      have hd2 : (-d) ^ 2 ≤ (9 / X) ^ 2 := by
        rw [neg_sq]; exact pow_le_pow_left₀ (abs_nonneg d) hd9 2 |>.trans' (by rw [sq_abs])
      calc X * w * |Real.exp (-d) - 1 - -d| ≤ X * 16 * (9 / X) ^ 2 := by
            have h1 : X * w ≤ X * 16 := mul_le_mul_of_nonneg_left hw16 hX0.le
            have h2 : |Real.exp (-d) - 1 - -d| ≤ (9 / X) ^ 2 := hT.trans hd2
            exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
        _ = 1296 / X := by field_simp; ring
    -- |w − wc||σ| ≤ 576ε
    have hB : |w * σ - wc * σ| ≤ 576 * ε := by
      rw [← sub_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ w - wc)]
      have h1 : w - wc ≤ 64 * ε := by
        have : wc * (1 + 4 * ε) - wc = 4 * ε * wc := by ring
        have hwc16 : wc ≤ 16 := le_trans hwc hw16
        nlinarith
      calc (w - wc) * |σ| ≤ (64 * ε) * 9 :=
            mul_le_mul h1 hσ9 (abs_nonneg _) (by positivity)
        _ = 576 * ε := by ring
    have hlip := lip_Phi hL ω (X * (w - w')) (wc * σ)
    have hsum : |X * (w - w') - wc * σ| ≤ 576 * ε + 1296 / X := by
      have := abs_sub_le (X * (w - w')) (w * σ) (wc * σ)
      linarith
    calc ‖Phi ω (X * (w - w')) - Phi ω (wc * σ)‖
        ≤ (Lψ + 2 * Real.pi * |ω|) * |X * (w - w') - wc * σ| := hlip
      _ ≤ (Lψ + 2 * Real.pi * |ω|) * (576 * ε + 1296 / X) := mul_le_mul_of_nonneg_left hsum hLω

/-! ## 3. Contagem de pares numa janela larga -/

/-- Indicador da janela larga `|bk − al| ≤ 288Y`. -/
noncomputable def janelaL (a b Y : ℝ) (k l : ℕ) : ℝ := if |b * k - a * l| ≤ 288 * Y then 1 else 0

theorem conta_larga (B : Finset (ℕ × ℕ)) (K : ℕ) (hB : ∀ P ∈ B, P.1 * P.2 ∈ Finset.Icc 1 K)
    {a b Y : ℝ} (hY : 0 < Y) (ha : Y ≤ a) (hb : Y ≤ b) :
    ∑ P ∈ B, ∑ P' ∈ B, janelaL a b Y (P.1 * P.2) (P'.1 * P'.2)
      ≤ 608 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by
  have ha0 : 0 < a := lt_of_lt_of_le hY ha
  have hb0 : 0 < b := lt_of_lt_of_le hY hb
  set ind : ℕ → ℕ → ℝ := fun k l => janelaL a b Y k l / 32 with hind
  have e := soma_dupla_reagrupa B K hB (fun _ => 1) (fun _ => 1) ind
  simp only [one_mul] at e
  have hrow : ∀ k ∈ Finset.Icc 1 K, ∑ l ∈ Finset.Icc 1 K, ind k l ≤ 19 := by
    intro k _
    have h1 : ∑ l ∈ Finset.Icc 1 K, janelaL a b Y k l
        ≤ (((Finset.Icc (1 : ℕ) K).filter (fun l : ℕ => |b * k - a * (l : ℝ)| ≤ 288 * Y)).card : ℝ) := by
      rw [Finset.natCast_card_filter]
      exact le_of_eq rfl
    have h2 := card_janela_le K (c := b * k) ha0 (by linarith : (0 : ℝ) ≤ 288 * Y)
    have h3 : 2 * (288 * Y) / a ≤ 576 := by rw [div_le_iff₀ ha0]; linarith
    rw [hind, ← Finset.sum_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hcol : ∀ l ∈ Finset.Icc 1 K, ∑ k ∈ Finset.Icc 1 K, ind k l ≤ 19 := by
    intro l _
    have h1 : ∑ k ∈ Finset.Icc 1 K, janelaL a b Y k l
        ≤ (((Finset.Icc (1 : ℕ) K).filter (fun k : ℕ => |a * l - b * (k : ℝ)| ≤ 288 * Y)).card : ℝ) := by
      rw [Finset.natCast_card_filter]
      refine le_of_eq (Finset.sum_congr rfl fun k _ => ?_)
      unfold janelaL
      rw [abs_sub_comm]
    have h2 := card_janela_le K (c := a * l) hb0 (by linarith : (0 : ℝ) ≤ 288 * Y)
    have h3 : 2 * (288 * Y) / b ≤ 576 := by rw [div_le_iff₀ hb0]; linarith
    rw [hind, ← Finset.sum_div, div_le_iff₀ (by norm_num : (0 : ℝ) < 32)]
    linarith
  have hcore := nucleo_contagem K
    (fun k => ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), (1 : ℝ))
    (fun l => ∑ P' ∈ B.filter (fun P' => P'.1 * P'.2 = l), (1 : ℝ))
    (fun _ => 1) ind (ρ := 1) one_pos
    (fun k hk => fibra_le_tau B K hk (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩))
    (fun l hl => by
      have := fibra_le_tau B K hl (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
      simpa using this)
    (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun k l => by simp only [hind, janelaL]; split_ifs <;> norm_num)
    hrow hcol
  have hT := soma_tau_sq_le K
  simp only [mul_one, inv_one, one_mul] at hcore
  have hsum : ∑ P ∈ B, ∑ P' ∈ B, janelaL a b Y (P.1 * P.2) (P'.1 * P'.2)
      = 32 * ∑ P ∈ B, ∑ P' ∈ B, ind (P.1 * P.2) (P'.1 * P'.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun P' _ => ?_
    rw [hind]; ring
  rw [hsum, e]
  linarith

end H1Lichtman

#print axioms H1Lichtman.lip_psi1
#print axioms H1Lichtman.lip_Phi
#print axioms H1Lichtman.nucleo_aprox
#print axioms H1Lichtman.conta_larga
