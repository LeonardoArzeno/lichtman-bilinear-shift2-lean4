/-
# A redução de h96 à média nas bases   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continua". Primeira peça do item (e) da etapa 1.3: a hipótese h96 de
  `prop91_de_lemaA1_96` (κ·T_R ≤ δ) fica reduzida ao momento com peso médio (controlado por
  `momento_medio_le`) mais a média nas bases (`media_bases`).

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `condEst_base` : os vetores de estados estão na base da Cor. 10.1.
  * `momento_fora` : fora da base os momentos são zero.
  * `momento_verd_fora` : nas bases fora da imagem de piV o momento verdadeiro é zero.
  * `h96_reducao` : (Cor101 C θ, C ≥ 0, HipSup, V_i > 0, R ≥ 1, B ≥ 2R·|J|, Y > 0, D ≥ 0,
    D·Y·M ≥ 2, N_y ≥ 2, K ≥ 1)
        κ·T_R ≤ Σ_{v ∈ base} ‖momento_medio(2R, v)‖ + κ·Σ_{H ∈ HH} ‖C_H‖·cotaH(H),   κ = V^{−(nA+1)}.

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; vem do Lema A.1 de Lü–Wang–Wu); `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1, Prop. 10.2 e §11.
-/
import H13MediaBases
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-- Os vetores de estados estão na base da Cor. 10.1. -/
theorem condEst_base {Dd : ℝ} (hA : 0 < Dd * O.Y * O.M) (hB : 0 < O.N) {v : ℕ × ℕ}
    (h : O.condEst Dd v) : v ∈ basePts (Dd * O.Y * O.M) O.N := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp h1
  obtain ⟨b1, b2⟩ := Finset.mem_Icc.mp h2
  unfold basePts
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩,
    Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩, h3⟩
  · exact le_trans (Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact hA)) a1
  · rw [show 16 * (Dd * O.Y * O.M) = 16 * Dd * O.Y * O.M by ring]; exact a2
  · exact le_trans (Nat.one_le_iff_ne_zero.mpr (by rw [Ne, Nat.ceil_eq_zero, not_le]; exact hB)) b1
  · exact le_trans b2 (Nat.floor_le_floor (by linarith))

/-- Fora da base os momentos são zero. -/
theorem momento_fora (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) (bw : ℕ → ℕ × ℕ → ℝ)
    {Dd : ℝ} {B N : ℕ} (hB : N * O.J.card ≤ B) (hA : 0 < Dd * O.Y * O.M) (hBN : 0 < O.N)
    {v : ℕ × ℕ} (hv : v ∉ basePts (Dd * O.Y * O.M) O.N) : O.momento bw Dd B N v = 0 := by
  classical
  rw [momento_geral_eq HS hV bw hB]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun f _ => Finset.sum_eq_zero (fun g _ => ?_)))
  have h0 : (f 0).1.1 ≠ v := by
    intro h0; apply hv; rw [← h0]
    exact condEst_base hA hBN (mem_estadosL.mp (f 0).2).1
  unfold PsiG
  split_ifs <;> simp_all

/-- Nas bases fora da imagem de `piV` o momento verdadeiro é zero. -/
theorem momento_verd_fora (HS : O.HipSup) (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B N : ℕ}
    (hB : N * O.J.card ≤ B) {v : ℕ × ℕ} (hv : v ∉ Finset.univ.image (O.piV Dd)) :
    O.momento bwVerd Dd B N v = 0 := by
  classical
  rw [momento_geral_eq HS hV bwVerd hB]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero (fun f _ => Finset.sum_eq_zero (fun g _ => ?_)))
  by_cases h0 : (f 0).1.1 = v
  · have hT := (mem_estadosL.mp (f 0).2).2
    by_cases hall : ∀ i j, (f 0).1.2 i j ∣ v.1
    · exfalso; apply hv
      have hd := prodTup_dvd HS hT hall
      have hmem : ((v, (f 0).1.2) : O.Est) ∈ O.estados Dd := by
        refine mem_estados.mpr ⟨?_, hT, hd⟩
        rw [← h0]; exact (mem_estadosL.mp (f 0).2).1
      exact Finset.mem_image.mpr ⟨⟨_, hmem⟩, Finset.mem_univ _, rfl⟩
    · push_neg at hall
      obtain ⟨i, j, hij⟩ := hall
      have hz : (∏ i : O.J, ∏ j : Fin (O.nA + 1), bwVerd ((f 0).1.2 i j) v) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        unfold bwVerd; rw [if_neg hij]
      have hz' : (((∏ i : O.J, ∏ j : Fin (O.nA + 1), bwVerd ((f 0).1.2 i j) v : ℝ)) : ℂ) = 0 := by
        rw [hz]; simp
      unfold PsiG
      split_ifs <;> first | (rw [hz']; ring) | rfl | simp
  · unfold PsiG
    split_ifs <;> simp_all

/-- **A redução de h96 ao item (d)**:
`κ·T_R ≤ Σ_{v ∈ base} ‖momento_medio(v)‖ + κ·Σ_H ‖C_H‖·cotaH(H)`. -/
theorem h96_reducao {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} {B R : ℕ} (hR : 1 ≤ R) (hB : 2 * R * O.J.card ≤ B)
    (hY : 0 < O.Y) (hD : 0 ≤ Dd) (hA2 : 2 ≤ Dd * O.Y * O.M) (hB2 : 2 ≤ O.N) {K : ℕ} (hK : 0 < K) :
    (O.V ^ (O.nA + 1))⁻¹ * TRsoma (O.piV Dd) (O.Amat O.bomL Dd) R ≤
      ∑ v ∈ basePts (Dd * O.Y * O.M) O.N, ‖O.momento bwMedio Dd B (2 * R) v‖ +
        (O.V ^ (O.nA + 1))⁻¹ * ∑ H ∈ O.HH Dd (2 * R),
          ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaH C θ Dd (2 * R) K H := by
  have hA : 0 < Dd * O.Y * O.M := by linarith
  have hBN : 0 < O.N := by linarith
  have hB' : 2 * R * O.J.card ≤ B := hB
  rw [traco_momento HS hV hB]
  have hsub : Finset.univ.image (O.piV Dd) ⊆ basePts (Dd * O.Y * O.M) O.N := by
    intro v hv
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv
    exact condEst_base hA hBN (mem_estados.mp s.2).1
  rw [Finset.sum_subset hsub (fun v _ hv => by
    rw [momento_verd_fora HS hV (by linarith [hB']) hv]; simp)]
  set κ := (O.V ^ (O.nA + 1))⁻¹ with hκ
  have hVpos : 0 < O.V := Finset.prod_pos (fun i _ => hV i i.2)
  have hκ0 : 0 ≤ κ := by positivity
  have hdif : ∑ v ∈ basePts (Dd * O.Y * O.M) O.N,
      (O.momento bwVerd Dd B (2 * R) v - O.momento bwMedio Dd B (2 * R) v) =
      ((κ : ℝ) : ℂ) * ∑ v ∈ basePts (Dd * O.Y * O.M) O.N, ∑ f : Fin (2 * R + 1) → O.estadosL Dd,
        ∑ g : Fin (2 * R) → (O.J → Fin (O.nA + 1)),
          (O.PsiG bwVerd Dd (2 * R) v f g - O.PsiG bwMedio Dd (2 * R) v f g) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [momento_geral_eq HS hV bwVerd (by linarith [hB']), momento_geral_eq HS hV bwMedio (by linarith [hB']),
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [← Finset.sum_sub_distrib]
  have hmb := media_bases hC hC0 HS (N := 2 * R) (by omega) hY hD hA2 hB2 hK
  have hnorm : ‖∑ v ∈ basePts (Dd * O.Y * O.M) O.N,
      (O.momento bwVerd Dd B (2 * R) v - O.momento bwMedio Dd B (2 * R) v)‖ ≤
      κ * ∑ H ∈ O.HH Dd (2 * R), ‖O.CH Dd H.2.1 H.2.2 H.1‖ * O.cotaH C θ Dd (2 * R) K H := by
    rw [hdif, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hκ0]
    exact mul_le_mul_of_nonneg_left hmb hκ0
  have hre : ∑ v ∈ basePts (Dd * O.Y * O.M) O.N, (O.momento bwVerd Dd B (2 * R) v).re =
      ∑ v ∈ basePts (Dd * O.Y * O.M) O.N, (O.momento bwMedio Dd B (2 * R) v).re +
        (∑ v ∈ basePts (Dd * O.Y * O.M) O.N,
          (O.momento bwVerd Dd B (2 * R) v - O.momento bwMedio Dd B (2 * R) v)).re := by
    rw [Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Complex.sub_re]; ring
  rw [hre]
  have h1 : ∑ v ∈ basePts (Dd * O.Y * O.M) O.N, (O.momento bwMedio Dd B (2 * R) v).re ≤
      ∑ v ∈ basePts (Dd * O.Y * O.M) O.N, ‖O.momento bwMedio Dd B (2 * R) v‖ :=
    Finset.sum_le_sum (fun v _ => Complex.re_le_norm _)
  have h2 := le_trans (Complex.re_le_norm _) hnorm
  linarith

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.h96_reducao
