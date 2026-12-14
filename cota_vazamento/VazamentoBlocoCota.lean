/-
# A cota do vazamento num bloco (A, 2A], com todos os termos explícitos   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `bloco_cota` : |Σ_{A<n≤2A} Λ(n)·g(n+2)| ≤ (parte excepcional) + (resto Λ − Λ_z)
                     + 2^B·(tipo II uniforme + 2^B·(2 ln 2A + 3 ln W₀)·(tipo I uniforme)).

HIPÓTESES (no enunciado)
  * `hbil` : a cota bilinear de Lichtman no ponto x = A, para todo J com k elementos em [1, B],
             separados por 3 (BilinearLichtman, VazamentoBilinear.lean).
  * `hTI`  : o enunciado de TI_cota, que vem de BVMoebius (VazamentoTipoIBase.lean).
  * `hEbv` : uma cota da soma de Bombieri–Vinogradov para primos (PaperLib, formal).
-/
import VazamentoTipoIIBloco
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

theorem bloco_cota {α β ζ : ℝ} {A : ℕ} (hA : 4 ≤ A)
    {W₀ P t₀ t₁ R : ℕ} (hP : 1 ≤ P) (ht₀ : 2 ^ t₀ ≤ W₀) (ht₁ : 2 * A / W₀ < 2 ^ (t₁ + 1))
    (ht : t₀ ≤ t₁) (hPt : P ≤ 2 ^ t₀) (hW₀ : 1 ≤ W₀) (hW₀A : W₀ ^ 2 ≤ 2 * A)
    (hz2 : 2 ≤ zz ζ A) (hzA : zz ζ A ≤ A)
    {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    (hY1 : 1 ≤ Y) (hAY : 2 * Y ≤ A)
    {Plow Pmax : ℝ} (hPl : 0 < Plow) (hPm : 1 ≤ Pmax)
    (hlam : ∀ j ∈ Finset.Icc 1 (nB α β A), 1 ≤ lam α A j)
    (h30 : ∀ j ∈ Finset.Icc 1 (nB α β A), 30 * (nB α β A : ℝ) ≤ lam α A j)
    (hPr : ∀ j ∈ Finset.Icc 1 (nB α β A), ∀ p ∈ Pint α A j, Y < p ∧ Plow ≤ p ∧ (p : ℝ) ≤ Pmax)
    (hR : 124 * (nB α β A : ℝ) ≤ R + 2)
    {Ebv : ℝ} (hEbv : ∑ q ∈ Finset.Icc 1 ⌊(⌊Y⌋₊ : ℝ) * Pmax ^ (R + 1)⌋₊,
      Chebyshev.maxPsiModErrorInterval (2 * (A : ℝ)) q ≤ Ebv)
    {k : ℕ} {η : ℝ → ℝ} (hη : ParticaoUnidade η) {jmax : ℤ} (hjmax : Pmax ^ k < 2 ^ (jmax + 1))
    {K AH δ : ℝ} (hK : 0 ≤ K)
    (hbil : ∀ J : Finset ℕ, J.card = k → J ⊆ Finset.Icc 1 (nB α β A) →
      (∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j) →
      ∀ M N : ℝ, (A : ℝ) ^ δ ≤ M → (A : ℝ) ^ δ ≤ N → (A : ℝ) / 4 ≤ M * N →
      M * N ≤ 3 * A →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log A) ^ (2 : ℝ)) →
      ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2),
          (SY α ζ A η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log A) ^ (-AH))
    (hδM : (A : ℝ) ^ δ ≤ 2 ^ t₀) (hδN : (A : ℝ) ^ δ ≤ (A : ℝ) / 2 ^ (t₁ + 1))
    (hlog2 : Real.log (2 * A) ≤ (Real.log A) ^ (2 : ℝ))
    {A₂ B₂ K₂ : ℝ} (hTI : TIprop A₂ B₂ K₂) (hA₂ : 0 < A₂) (hB₂ : 0 < B₂) (hK₂ : 0 ≤ K₂)
    (hlev : 2 * ((W₀ ^ 2 : ℕ) : ℝ) * (zz ζ A) ^ R * Pmax ^ R
      ≤ Real.sqrt (A / Y) / (Real.log (3 * A)) ^ B₂) :
    |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2)|
      ≤ Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
          (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
            (Real.exp 1 * 2 ^ (3 * k) / 2 ^ (nB α β A)
              + 4 * ((62 * (nB α β A : ℝ)) ^ (R + 1) / (R + 1).factorial))
          + 4 * Ebv)
        + Hm * ⌊Y⌋₊ * (2 * Real.sqrt (2 * A) * Real.log (2 * A))
        + 2 ^ (nB α β A) * (TIIU A P t₀ t₁ (nB α β A) (Finset.Icc (-2 : ℤ) jmax).card Y Hm K AH
            Plow Pmax
          + 2 ^ (nB α β A) * ((2 * Real.log (2 * A) + 3 * Real.log W₀) *
            TIU A₂ K₂ A (W₀ ^ 2) R (zz ζ A) Y Hm
              ((Finset.Icc 1 (nB α β A)).biUnion (Pint α A)))) := by
  have hAr : (4 : ℝ) ≤ A := by exact_mod_cast hA
  have hW₀le : (W₀ : ℝ) ≤ A := by
    have : W₀ ≤ A := by nlinarith
    exact_mod_cast this
  rw [bloco_decomp (α := α) (x := A) (nB α β A) k (zz ζ A) W₀ (gV h) hW₀le]
  have hE := exc_total (k := k) hY hH (by omega : 2 ≤ A) hlam h30
    (fun j hj p hp => ⟨(hPr j hj p hp).1, (hPr j hj p hp).2.2⟩) hPm hR hEbv
  have hN := cota_np (α := α) (x := A) (nB α β A) k hY hH (by omega : 1 ≤ A) hzA
  have hP3 : ∀ j ∈ Finset.Icc 1 (nB α β A), ∀ p ∈ Pint α A j, 2 < p ∧ Y ≤ p ∧ (p : ℝ) ≤ Pmax := by
    intro j hj p hp
    have h2 := p_maior_que_dois (hlam j hj) hp
    exact ⟨by exact_mod_cast h2, (hPr j hj p hp).1.le, (hPr j hj p hp).2.2⟩
  set TT := TIIU A P t₀ t₁ (nB α β A) (Finset.Icc (-2 : ℤ) jmax).card Y Hm K AH Plow Pmax
  set TU := (2 * Real.log (2 * A) + 3 * Real.log W₀) *
    TIU A₂ K₂ A (W₀ ^ 2) R (zz ζ A) Y Hm ((Finset.Icc 1 (nB α β A)).biUnion (Pint α A))
  have hH_bound : ∀ H ∈ (Finset.Icc 1 (nB α β A)).powerset.filter (tipico k),
      |∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LogZ (zz ζ A)) n *
          (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
        - ∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LamLe (zz ζ A) W₀ * Rz (zz ζ A)) n *
          (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
        + ∑ n ∈ Finset.Ioc A (2 * A), (bV (zz ζ A) W₀ * Bc (zz ζ A) W₀) n *
          (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))|
      ≤ TT + 2 ^ (nB α β A) * TU := by
    intro H hH'
    have hm := Finset.mem_filter.mp hH'
    have hHB := Finset.mem_powerset.mp hm.1
    have hspec := ativo_spec hm.2
    have hI := TI_H hTI hA₂ hB₂ hK₂ (by omega : 2 ≤ A) hW₀ hW₀A hz2 hY hH hY1 hAY hP3 hPm hlev hHB
    have hII := TII_H hA hP ht₀ ht₁ ht hPt hW₀ hY hH hHB hm.2 hPl hPm hlam hPr hη hjmax hK
      (hbil (ativo k H) hspec.2.1 (hspec.1.trans hHB) hspec.2.2) hδM hδN hlog2
    calc _ ≤ |∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LogZ (zz ζ A)) n *
            (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
          - ∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LamLe (zz ζ A) W₀ * Rz (zz ζ A)) n *
            (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))|
          + |∑ n ∈ Finset.Ioc A (2 * A), (bV (zz ζ A) W₀ * Bc (zz ζ A) W₀) n *
            (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))| := abs_add_le _ _
      _ ≤ (|∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LogZ (zz ζ A)) n *
            (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))|
          + |∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LamLe (zz ζ A) W₀ * Rz (zz ζ A)) n *
            (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))|) + TT :=
          add_le_add (abs_sub _ _) hII
      _ ≤ 2 ^ (nB α β A) * TU + TT := add_le_add hI le_rfl
      _ = TT + 2 ^ (nB α β A) * TU := by ring
  have hTT0 : 0 ≤ TT + 2 ^ (nB α β A) * TU := by
    -- H = ∅ não é típico em geral; usamos a cota de um H típico qualquer, ou a positividade
    have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
    have hTU : 0 ≤ TU := le_trans (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (TI_S hTI hA₂ hB₂ hK₂ (by omega : 2 ≤ A) hW₀ hW₀A (by linarith) hY hH hY1 hAY hP3 hPm hlev
        (S := ∅) (Finset.empty_subset _))
    have hTT : 0 ≤ TT := by
      have hL : 0 ≤ Real.log (2 * (A : ℝ)) := Real.log_nonneg (by linarith)
      have hY₁ : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by have := log_nonneg_nat ⌊Y⌋₊; linarith
      have hL2 : 0 ≤ 1 + Real.log (2 * (A : ℝ)) := by linarith
      simp only [TT, TIIU]
      positivity
    positivity
  have hcardtyp : (((Finset.Icc 1 (nB α β A)).powerset.filter (tipico k)).card : ℝ)
      ≤ 2 ^ (nB α β A) := by
    have h1 := Finset.card_filter_le (Finset.Icc 1 (nB α β A)).powerset (tipico k)
    rw [Finset.card_powerset, Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact_mod_cast h1
  have hT : |∑ H ∈ (Finset.Icc 1 (nB α β A)).powerset with tipico k H,
      (∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LogZ (zz ζ A)) n *
          (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
        - ∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LamLe (zz ζ A) W₀ * Rz (zz ζ A)) n *
          (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
        + ∑ n ∈ Finset.Ioc A (2 * A), (bV (zz ζ A) W₀ * Bc (zz ζ A) W₀) n *
          (gV h (n + 2) * padrao α A (nB α β A) H (n + 2)))|
      ≤ 2 ^ (nB α β A) * (TT + 2 ^ (nB α β A) * TU) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum hH_bound).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcardtyp hTT0
  calc _ ≤ |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2) * excep α A (nB α β A) k (n + 2)|
        + |∑ n ∈ Finset.Ioc A (2 * A), (Λ n - LamZ (zz ζ A) n) * gV h (n + 2) *
            tipT α A (nB α β A) k (n + 2)|
        + |∑ H ∈ (Finset.Icc 1 (nB α β A)).powerset with tipico k H,
            (∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LogZ (zz ζ A)) n *
                (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
              - ∑ n ∈ Finset.Ioc A (2 * A), (aV (zz ζ A) W₀ * LamLe (zz ζ A) W₀ * Rz (zz ζ A)) n *
                (gV h (n + 2) * padrao α A (nB α β A) H (n + 2))
              + ∑ n ∈ Finset.Ioc A (2 * A), (bV (zz ζ A) W₀ * Bc (zz ζ A) W₀) n *
                (gV h (n + 2) * padrao α A (nB α β A) H (n + 2)))| := by
        refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add hE hN) hT

end CotaDoVazamento

#print axioms CotaDoVazamento.bloco_cota
