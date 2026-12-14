/-
# A cota do bloco com os parâmetros escolhidos em função de A   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  H1inst  : a hipótese bilinear de Lichtman nos parâmetros A = 60, δ = 1/100, C = 2.
  BVPinst : Bombieri–Vinogradov para primos (PaperLib) com expoente 2.
  cotaBloco : o lado direito de `bloco_cota` com W₀, P, t₀, t₁, R, Plow, Pmax, jmax de A.

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `H1inst_de` : BilinearLichtman α β ζ ⟹ ∃ η k K x₀ com H1inst.
  * `BVPinst_de`: a PaperLib dá B₃, C₃ com BVPinst.
  * `bloco_inst`: |Σ_{A<n≤2A} Λ(n)·g(n+2)| ≤ cotaBloco, sob hipóteses numéricas sobre u = ln A.
-/
import VazamentoPecas
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

def H1inst (α β ζ : ℝ) (η : ℝ → ℝ) (k : ℕ) (K x₀ : ℝ) : Prop :=
  ∀ x : ℝ, x₀ ≤ x → ∀ J : Finset ℕ, J.card = k → J ⊆ Finset.Icc 1 (nB α β x) →
    (∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j) →
    ∀ M N : ℝ, x ^ ((1 : ℝ) / 100) ≤ M → x ^ ((1 : ℝ) / 100) ≤ N → x / 4 ≤ M * N →
      M * N ≤ 3 * x →
    ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
      (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
    ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log x) ^ (2 : ℝ)) →
    ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2), (SY α ζ x η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
      ≤ K * (M * N) * 2 ^ j * (Real.log x) ^ (-(60 : ℝ))

theorem H1inst_de {α β ζ : ℝ} (h : BilinearLichtman α β ζ) :
    ∃ η : ℝ → ℝ, ParticaoUnidade η ∧ ∃ k : ℕ, 1 ≤ k ∧ ∃ K x₀ : ℝ, 0 ≤ K ∧ H1inst α β ζ η k K x₀ := by
  obtain ⟨η, hη, h1⟩ := h
  obtain ⟨k, hk, K, x₀, hK, hb⟩ := h1 60 ((1 : ℝ) / 100) 2 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨η, hη, k, hk, K, x₀, hK, hb⟩

def BVPinst (B₃ C₃ : ℝ) : Prop :=
  ∀ x : ℝ, 2 ≤ x → ∀ Q : ℝ, Q ≤ Real.sqrt x / (Real.log x) ^ B₃ →
    (∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, Chebyshev.maxPsiModErrorInterval x q) ≤ C₃ * x / (Real.log x) ^ (2 : ℝ)

theorem BVPinst_de : ∃ B₃ C₃ : ℝ, 0 < B₃ ∧ 0 < C₃ ∧ BVPinst B₃ C₃ := by
  obtain ⟨B, hB, C, hC, h⟩ := Chebyshev.exists_bombieri_vinogradov_psiIntMod (2 : ℝ) (by norm_num)
  exact ⟨B, C, hB, hC, h⟩

/-- O lado direito de `bloco_cota` com os parâmetros de A. -/
noncomputable def cotaBloco (α β ζ κ : ℝ) (k : ℕ) (K K₂ C₃ : ℝ) (A : ℕ) (Y Hm : ℝ) : ℝ :=
  Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
      (⌊Y⌋₊ * Real.log (2 * A) + 12 * A * (Real.log ⌊Y⌋₊ + 1) *
        (Real.exp 1 * 2 ^ (3 * k) / 2 ^ (nB α β A)
          + 4 * ((62 * (nB α β A : ℝ)) ^ (Rf κ A + 1) / (Rf κ A + 1).factorial))
      + 4 * (C₃ * (2 * A) / (Real.log (2 * A)) ^ (2 : ℝ)))
    + Hm * ⌊Y⌋₊ * (2 * Real.sqrt (2 * A) * Real.log (2 * A))
    + 2 ^ (nB α β A) * (TIIU A (Pf A) (t0f A) (t1f A) (nB α β A)
        (Finset.Icc (-2 : ℤ) (jmaxf β k A)).card Y Hm K 60 (Plowf α A) (Pmaxf β A)
      + 2 ^ (nB α β A) * ((2 * Real.log (2 * A) + 3 * Real.log (W0f A)) *
        TIU 20 K₂ A (W0f A ^ 2) (Rf κ A) (zz ζ A) Y Hm
          ((Finset.Icc 1 (nB α β A)).biUnion (Pint α A))))

theorem exp50_ge {A : ℕ} (hu : 1000 ≤ Real.log A) : 2 ≤ Real.exp (Real.log A / 50) := by
  have := Real.add_one_le_exp (Real.log A / 50); linarith

theorem bloco_inst {c α β ζ κ γ₀ : ℝ} (hc0 : 0 ≤ c) (hα0 : 0 ≤ α) (hαβ0 : 0 ≤ β - α)
    (hαβ1 : β - α ≤ 1) (hβ0 : 0 ≤ β) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hκ0 : 0 ≤ κ)
    (hκζ : κ + ζ ≤ γ₀) (hκβ : κ + β ≤ γ₀)
    {η : ℝ → ℝ} (hη : ParticaoUnidade η) {k : ℕ} {K x₀ : ℝ} (hK : 0 ≤ K)
    (hH1 : H1inst α β ζ η k K x₀)
    {B₂ K₂ : ℝ} (hTI : TIprop 20 B₂ K₂) (hB₂ : 0 < B₂) (hK₂ : 0 ≤ K₂)
    {B₃ C₃ : ℝ} (hB₃ : 0 < B₃) (hbvp : BVPinst B₃ C₃)
    {A : ℕ} (hA4 : 4 ≤ A) (hx₀ : x₀ ≤ A)
    (hu : 1000 ≤ Real.log A)
    (hc400 : 3 * (Real.log A) ^ c ≤ Real.log A / 400)
    (hcα : 3 * (Real.log A) ^ c ≤ (Real.log A) ^ α)
    (h60 : 60 * Real.log (Real.log A) ≤ (Real.log A) ^ α)
    (hκ1000 : 1000 * (Real.log (Real.log A) + 40) ≤ (Real.log A) ^ κ)
    (hγ4 : 4 * (Real.log A) ^ γ₀ ≤ Real.log A / 100)
    (hB₂u : B₂ * Real.log (2 * Real.log A) ≤ Real.log A / 100)
    (hB₃u : B₃ * Real.log (2 * Real.log A) ≤ Real.log A / 100)
    (h10 : 4 * (Real.log A) ^ 10 ≤ Real.exp (Real.log A / 50))
    {h : ℕ → ℝ} {Y Hm : ℝ} (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    (hY1 : 1 ≤ Y) (hYu : Y ≤ Real.exp (3 * (Real.log A) ^ c)) :
    |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2)| ≤ cotaBloco α β ζ κ k K K₂ C₃ A Y Hm := by
  have hu1 : 1 ≤ Real.log A := by linarith
  have hu2 : 2 ≤ Real.log A := by linarith
  have he50 := exp50_ge hu
  have hW := W0_pos he50
  have hκ1 : 1 ≤ (Real.log A) ^ κ := rpow_ge_one hu1 hκ0
  have hPm : 1 ≤ Pmaxf β A := by
    unfold Pmaxf; exact Real.one_le_exp (Real.rpow_nonneg (by linarith) β)
  have hPr := primos_medios hαβ0 hu1 hcα hYu
  have hlev := nivel_TI (ζ := ζ) (β := β) (κ := κ) hu hB₂.le hκζ hκβ hc400 hγ4 hB₂u hY1 hYu
  have hEbv : ∑ q ∈ Finset.Icc 1 ⌊(⌊Y⌋₊ : ℝ) * Pmaxf β A ^ (Rf κ A + 1)⌋₊,
      Chebyshev.maxPsiModErrorInterval (2 * (A : ℝ)) q
        ≤ C₃ * (2 * A) / (Real.log (2 * A)) ^ (2 : ℝ) := by
    apply hbvp (2 * (A : ℝ)) (by have : (4 : ℝ) ≤ A := by exact_mod_cast hA4
                                 linarith)
    exact nivel_BV hu hB₃.le hκβ hκ1 hc400 hγ4 hB₃u hY1 hYu
  have hbil : ∀ J : Finset ℕ, J.card = k → J ⊆ Finset.Icc 1 (nB α β A) →
      (∀ i ∈ J, ∀ j ∈ J, i < j → i + 3 ≤ j) →
      ∀ M N : ℝ, (A : ℝ) ^ ((1 : ℝ) / 100) ≤ M → (A : ℝ) ^ ((1 : ℝ) / 100) ≤ N →
        (A : ℝ) / 4 ≤ M * N → M * N ≤ 3 * A →
      ∀ u₁ v₁ u₂ v₂ : ℕ, (∀ m ∈ Finset.Ioc u₁ v₁, M < m ∧ (m : ℝ) ≤ 2 * M) →
        (∀ n ∈ Finset.Ioc u₂ v₂, N < n ∧ (n : ℝ) ≤ 2 * N) →
      ∀ b : ℕ → ℝ, (∀ n, |b n| ≤ (Real.log A) ^ (2 : ℝ)) →
      ∀ j : ℤ, ∑ q ∈ Finset.Icc 1 (⌊4 * M * N⌋₊ + 2),
          (SY α ζ A η J u₁ v₁ u₂ v₂ b (2 ^ j) q) ^ 2
          ≤ K * (M * N) * 2 ^ j * (Real.log A) ^ (-(60 : ℝ)) :=
    hH1 (A : ℝ) hx₀
  exact bloco_cota hA4 (P_pos hu2) (t0_spec hW).1 (t1_spec hu1 hW).2 (t0_le_t1 hu1 hW)
    (P_le_t0 (by linarith) he50 h10) hW (W0_sq hu1) (z_ge_two hu1 hζ0) (z_le_A hu1 hζ1)
    hY hH hY1 (fato_AY hu hc400 hYu) (Real.exp_pos _) hPm (lam_ge_one hα0 hu1)
    (lam_ge_30B hαβ0 hαβ1 hu1 h60) hPr (hR_exc hαβ0 hαβ1 hu1 hκ1000) hEbv hη
    (jmax_spec (by linarith)) hK hbil (delta_M hu) (delta_N hu) (fato_log2 hu2) hTI
    (by norm_num) hB₂ hK₂ hlev

end CotaDoVazamento

#print axioms CotaDoVazamento.bloco_inst
