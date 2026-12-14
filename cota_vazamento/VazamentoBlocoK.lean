/-
# A cota do bloco por uma soma de 15 formas pequenas   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

DEFINIÇÕES
  Ktot : a soma das 15 formas K1/K2/K3 (só depende de A e das constantes).

O QUE ESTÁ PROVADO
  * `rhs_le` : cotaBloco ≤ Ktot, sob hipóteses numéricas sobre u = ln A e a classe (Y, Hm).
-/
import VazamentoBlocoInst
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

theorem pot_R1 {u κ e γ₀ : ℝ} {R : ℕ} (hu1 : 1 ≤ u) (hκ1 : 1 ≤ u ^ κ) (hR : (R : ℝ) ≤ u ^ κ)
    (he : κ + e ≤ γ₀) {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ Real.exp (u ^ e)) :
    X ^ (R + 1) ≤ Real.exp (2 * u ^ γ₀) := by
  have hu0 : 0 < u := by linarith
  calc X ^ (R + 1) ≤ Real.exp (u ^ e) ^ (R + 1) := pow_le_pow_left₀ hX0 hX _
    _ = Real.exp (((R + 1 : ℕ) : ℝ) * u ^ e) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (2 * u ^ γ₀) := by
        apply Real.exp_le_exp.mpr
        push_cast
        have h1 : (R : ℝ) + 1 ≤ 2 * u ^ κ := by linarith
        have h2 : 0 ≤ u ^ e := Real.rpow_nonneg hu0.le e
        calc ((R : ℝ) + 1) * u ^ e ≤ (2 * u ^ κ) * u ^ e := mul_le_mul_of_nonneg_right h1 h2
          _ = 2 * u ^ (κ + e) := by rw [Real.rpow_add hu0]; ring
          _ ≤ 2 * u ^ γ₀ := by linarith [rpow_le_rpow_exp (a := κ + e) (b := γ₀) hu1 he]

theorem pot_R {u κ e γ₀ : ℝ} {R : ℕ} (hu1 : 1 ≤ u) (hR : (R : ℝ) ≤ u ^ κ)
    (he : κ + e ≤ γ₀) (he1 : 1 ≤ u ^ e) {X : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ Real.exp (u ^ e)) :
    (X + 1) ^ R ≤ Real.exp (2 * u ^ γ₀) := by
  have hu0 : 0 < u := by linarith
  have h2 : X + 1 ≤ Real.exp (1 + u ^ e) := by
    rw [Real.exp_add]
    have := Real.one_le_exp (Real.rpow_nonneg hu0.le e)
    have h3 := dois_lt_exp_um
    nlinarith
  calc (X + 1) ^ R ≤ Real.exp (1 + u ^ e) ^ R := pow_le_pow_left₀ (by linarith) h2 _
    _ = Real.exp ((R : ℝ) * (1 + u ^ e)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.exp (2 * u ^ γ₀) := by
        apply Real.exp_le_exp.mpr
        have h4 : 0 ≤ (R : ℝ) := Nat.cast_nonneg R
        calc (R : ℝ) * (1 + u ^ e) ≤ (u ^ κ) * (2 * u ^ e) :=
              mul_le_mul hR (by linarith) (by linarith) (Real.rpow_nonneg hu0.le κ)
          _ = 2 * u ^ (κ + e) := by rw [Real.rpow_add hu0]; ring
          _ ≤ 2 * u ^ γ₀ := by linarith [rpow_le_rpow_exp (a := κ + e) (b := γ₀) hu1 he]

/-- A soma das 15 formas pequenas. -/
noncomputable def Ktot (c α κ γ₀ σ M K K₂ C₃ : ℝ) (k : ℕ) (A : ℕ) : ℝ :=
  (6 * (|M| + 1) * ((3 * k + 1) * 3 ^ (3 * k))) * (Real.log A) ^ (3 * k + 2) *
      Real.exp (0 * Real.log A + 3 * (Real.log A) ^ γ₀)
  + (3 * (|M| + 1) * ((3 * k + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k)) * 12 * 4 *
      (Real.exp 1 * 2 ^ (3 * k)) * 2) * A * (Real.log A) ^ (-σ)
  + (3 * (|M| + 1) * ((3 * k + 1) * 3 ^ (3 * k)) * 12 * 4 * 4) * A * (Real.log A) ^ (3 * k + 2) *
      Real.exp (-(Real.log A) ^ κ)
  + (3 * (|M| + 1) * ((3 * k + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k)) * 4 * (2 * C₃)) * A *
      (Real.log A) ^ (c + σ - 2)
  + (24 * (|M| + 1)) * (Real.log A) ^ 2 * Real.exp (1 / 2 * Real.log A + 3 * (Real.log A) ^ γ₀)
  + (6 * (2 * k + 4) * Real.sqrt (2880 * (|M| + 1) ^ 2 * K)) * A / (Real.log A) ^ 14
  + (3456 * (|M| + 1)) * A / (Real.log A) ^ 5
  + (1920 * (|M| + 1)) * (Real.log A) ^ 4 *
      Real.exp (49 / 50 * Real.log A + 3 * (Real.log A) ^ γ₀)
  + (142848 * (|M| + 1)) * A * (Real.log A) ^ 6 * Real.exp (-(Real.log A) ^ α)
  + (96 * (|M| + 1)) * (Real.log A) ^ 3 * Real.exp (1 / 2 * Real.log A + 4 * (Real.log A) ^ γ₀)
  + (240 * (|M| + 1)) * A * (Real.log A) ^ 6 * Real.exp (-(Real.log A) ^ κ)
  + (30 * (|M| + 1)) * (Real.log A) ^ 4 * Real.exp (1 / 25 * Real.log A + 5 * (Real.log A) ^ γ₀)
  + (240 * Real.exp 40 * (|M| + 1)) * A * (Real.log A) ^ 7 * Real.exp (-(Real.log A) ^ κ)
  + (60 * (|M| + 1)) * (Real.log A) ^ 5 * Real.exp (1 / 25 * Real.log A + 7 * (Real.log A) ^ γ₀)
  + (360 * 2 ^ 20 * (|M| + 1) * K₂) * A / (Real.log A) ^ 15

set_option maxHeartbeats 2000000 in
theorem rhs_le {c α β ζ κ γ₀ σ M : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hcγ : c ≤ γ₀)
    (hα0 : 0 ≤ α) (hαβ0 : 0 ≤ β - α) (hαβ1 : β - α ≤ 1) (hβ1 : β ≤ 1) (hβγ : β ≤ γ₀)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1)
    (hκζ : κ + ζ ≤ γ₀) (hκβ : κ + β ≤ γ₀)
    (hσ : σ = (β - α - 2 * c) / 2) (hσ0 : 0 < σ)
    {k : ℕ} (hk : 1 ≤ k) {K K₂ C₃ : ℝ} (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hC₃ : 0 ≤ C₃)
    {A : ℕ} (hA4 : 4 ≤ A) (hu : 1000 ≤ Real.log A)
    (hc400 : 3 * (Real.log A) ^ c ≤ Real.log A / 400)
    (hcα : 3 * (Real.log A) ^ c ≤ (Real.log A) ^ α)
    (hκ1000 : 1000 * (Real.log (Real.log A) + 40) ≤ (Real.log A) ^ κ)
    {Y Hm : ℝ} (hY1 : 1 ≤ Y) (hYu : Y ≤ Real.exp (3 * (Real.log A) ^ c))
    (hHm0 : 0 ≤ Hm) (hHmc : Hm ≤ 3 * (|M| + 1) * (Real.log A) ^ c) :
    cotaBloco α β ζ κ k K K₂ C₃ A Y Hm ≤ Ktot c α κ γ₀ σ M K K₂ C₃ k A := by
  -- átomos
  have hu1 : 1 ≤ Real.log A := by linarith
  have hu2 : 2 ≤ Real.log A := by linarith
  have hu0 : 0 ≤ Real.log A := by linarith
  have he50 := exp50_ge hu
  have hW := W0_pos he50
  have hA0 : (0 : ℝ) < A := by have := um_le_A hu1; exact_mod_cast this
  have hHmu : Hm ≤ 3 * (|M| + 1) * Real.log A :=
    hHmc.trans (mul_le_mul_of_nonneg_left (rpow_le_self' hu1 hc1) (by positivity))
  obtain ⟨hFYc, hlY0, hlYc⟩ := atom_floorY hY1 hYu
  have hFY0 : (0 : ℝ) ≤ ⌊Y⌋₊ := Nat.cast_nonneg _
  have hcγ' : (Real.log A) ^ c ≤ (Real.log A) ^ γ₀ := rpow_le_rpow_exp hu1 hcγ
  have hγ0 : 0 ≤ (Real.log A) ^ γ₀ := Real.rpow_nonneg hu0 _
  have hFYγ : (⌊Y⌋₊ : ℝ) ≤ Real.exp (3 * (Real.log A) ^ γ₀) :=
    hFYc.trans (Real.exp_le_exp.mpr (by linarith))
  have hc1' : 1 ≤ (Real.log A) ^ c := rpow_ge_one hu1 hc0
  have hcu := rpow_le_self' hu1 hc1
  have hΛa0 : 0 ≤ Real.log ⌊Y⌋₊ + 1 := by linarith
  have hΛac : Real.log ⌊Y⌋₊ + 1 ≤ 4 * (Real.log A) ^ c := by linarith
  have hΛau : Real.log ⌊Y⌋₊ + 1 ≤ 4 * Real.log A := by linarith
  have hΛb0 : 0 ≤ 1 + Real.log ⌊Y⌋₊ := by linarith
  have hΛbu : 1 + Real.log ⌊Y⌋₊ ≤ 4 * Real.log A := by linarith
  obtain ⟨hL0, hL⟩ := atom_log2A hu1
  have hLu : Real.log A ≤ Real.log (2 * A) := by
    rw [Real.log_mul (by norm_num) hA0.ne']
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hNH0 : 0 ≤ (3 * (k : ℝ) + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k) := by positivity
  have hNH1 := atom_NH hαβ0 hαβ1 hu1 k
  have hNH2 := atom_NH_fino hαβ0 hαβ1 hσ0 hu1 hk (α := α) (β := β)
  have hC₁ : 0 ≤ (3 * (k : ℝ) + 1) * 3 ^ (3 * k) := by positivity
  have hk0 : (0 : ℝ) < 3 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hCk : 0 ≤ (3 * (k : ℝ) + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k) := by
    have h1 : 0 < σ / (3 * k) := div_pos hσ0 hk0
    have h2 : 0 < 2 / (σ / (3 * k)) + 1 := by have := div_pos two_pos h1; linarith
    positivity
  have hBu := two_pow_B_le_u hαβ0 hαβ1 hu1 (α := α) (β := β)
  have hBge := two_pow_B_ge hu1 (α := α) (β := β)
  have hBlog := B_le_two_log hαβ0 hαβ1 hu1 (α := α) (β := β)
  have hll : Real.log (Real.log A) ≤ Real.log A - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hll0 : 0 ≤ Real.log (Real.log A) := Real.log_nonneg hu1
  have hBn : (nB α β A : ℝ) ≤ 2 * Real.log A := by linarith
  have hBn0 : (0 : ℝ) ≤ nB α β A := Nat.cast_nonneg _
  have hF62 := fat_R hu1 hκ1000 (x := 62 * (nB α β A : ℝ)) (by positivity) (by linarith)
  have hF620 : 0 ≤ (62 * (nB α β A : ℝ)) ^ (Rf κ A + 1) / ((Rf κ A + 1).factorial : ℝ) := by
    positivity
  have hS := atom_sqrt2A hu1
  have hS0 : 0 ≤ Real.sqrt (2 * (A : ℝ)) := Real.sqrt_nonneg _
  have hnT := nT_le hu2 he50
  have hnT0 : (0 : ℝ) ≤ ((t1f A + 1 - t0f A : ℕ) : ℝ) := Nat.cast_nonneg _
  have hPu := P_le A hu0
  have hP0 : (0 : ℝ) ≤ Pf A := Nat.cast_nonneg _
  have hPge := P_ge hu2
  have hJ := card_J0_le hβ1 hu1 (k := k) (β := β)
  have hJ0 : (0 : ℝ) ≤ ((Finset.Icc (-2 : ℤ) (jmaxf β k A)).card : ℝ) := Nat.cast_nonneg _
  have hT := two_pow_t1_le hu1 he50
  have hT0 : (0 : ℝ) ≤ 2 ^ (t1f A + 1) := by positivity
  have hEγ : 0 ≤ 3 * (Real.log A) ^ γ₀ := by positivity
  have hPm0 : 0 ≤ Pmaxf β A := (Real.exp_pos _).le
  have hPmE : Pmaxf β A ≤ Real.exp ((Real.log A) ^ β) := le_refl _
  have hLW0 : 0 ≤ Real.log (W0f A) := log_nonneg_nat _
  have hLW := log_W0_le he50
  obtain ⟨hG0, hG⟩ := G_le hu1 hHm0 hHmu hBu hL0 hL hLW0 hLW
  have hWsq : ((W0f A ^ 2 : ℕ) : ℝ) ≤ Real.exp (Real.log A / 25) := by
    push_cast
    calc (W0f A : ℝ) ^ 2 ≤ Real.exp (Real.log A / 50) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (W0_le A) 2
      _ = Real.exp (Real.log A / 25) := by rw [← Real.exp_nat_mul]; ring_nf
  have hWsq0 : (0 : ℝ) ≤ ((W0f A ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hLQ0 : 0 ≤ Real.log ((W0f A ^ 2 : ℕ) : ℝ) := log_nonneg_nat _
  have hLQ : 1 + Real.log ((W0f A ^ 2 : ℕ) : ℝ) ≤ Real.log A := by
    have hpos : (0 : ℝ) < ((W0f A ^ 2 : ℕ) : ℝ) := by
      have : 1 ≤ W0f A ^ 2 := Nat.one_le_pow _ _ (by omega)
      exact_mod_cast this
    have := Real.log_le_log hpos hWsq
    rw [Real.log_exp] at this
    linarith
  have hmz0 : 0 ≤ ∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p := Finset.sum_nonneg fun p _ => by positivity
  have hmz := soma_Pz_zz hζ0 hζ1 hu1 (A := A)
  have hFmz := fat_R hu1 hκ1000 hmz0 (by linarith)
  have hFmz0 : 0 ≤ (∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) ^ (Rf κ A + 1) / ((Rf κ A + 1).factorial : ℝ) :=
    by positivity
  have hX : Real.exp (∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) ≤ Real.exp 40 * Real.log A := by
    calc Real.exp (∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) ≤ Real.exp (Real.log (Real.log A) + 40) :=
          Real.exp_le_exp.mpr hmz
      _ = Real.exp 40 * Real.log A := by
          rw [Real.exp_add, Real.exp_log (by linarith)]; ring
  have hX0 := (Real.exp_pos (∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p)).le
  have hsP0 : 0 ≤ ∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), (1 : ℝ) / p :=
    Finset.sum_nonneg fun p _ => by positivity
  have hsP := soma_PSall_le (β := β) hu1 hα0 (A := A)
  have hFs := fat_R hu1 hκ1000 hsP0 (by linarith)
  have hFs0 : 0 ≤ (∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), (1 : ℝ) / p) ^
      (Rf κ A + 1) / ((Rf κ A + 1).factorial : ℝ) := by positivity
  have hRκ := R_le_u (κ := κ) (A := A) hu0
  have hκ1' : 1 ≤ (Real.log A) ^ κ := rpow_ge_one hu1 hκ0
  have hz1 : ((Pz (zz ζ A)).card : ℝ) ≤ Real.exp ((Real.log A) ^ ζ) := by
    rw [← zz_eq]; exact card_Pz_le (Real.exp_pos _).le
  have hπ := pot_R1 hu1 hκ1' hRκ hκζ (Nat.cast_nonneg _) hz1
  have hπ0 : (0 : ℝ) ≤ ((Pz (zz ζ A)).card : ℝ) ^ (Rf κ A + 1) := by positivity
  have hπ' := pot_R hu1 hRκ hκζ (rpow_ge_one hu1 hζ0) (Nat.cast_nonneg _) hz1
  have hπ'0 : (0 : ℝ) ≤ (((Pz (zz ζ A)).card : ℝ) + 1) ^ (Rf κ A) := by positivity
  have hR1 : (Rf κ A : ℝ) + 1 ≤ 2 * Real.log A := by
    have := rpow_le_self' hu1 hκ1; linarith
  have hR10 : (0 : ℝ) ≤ (Rf κ A : ℝ) + 1 := by positivity
  have hPr := primos_medios (c := c) hαβ0 hu1 hcα hYu
  have hcP := card_PSall_le (le_refl _ |>.trans' (Real.one_le_exp (Real.rpow_nonneg hu0 β)))
    (fun j hj p hp => (hPr j hj p hp).2.2) (α := α) (β := β) (A := A)
  have hcP2 := pot_R1 hu1 hκ1' hRκ hκβ (Nat.cast_nonneg _) hcP
  have hcP0 : (0 : ℝ) ≤ (((Finset.Icc 1 (nB α β A)).biUnion (Pint α A)).card : ℝ) ^ (Rf κ A + 1) :=
    by positivity
  have hLAY := fato_logAY hu1 (by linarith) hY1 hYu (A := A)
  -- as 15 peças
  have b1 : Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) * (⌊Y⌋₊ * Real.log (2 * A))
      ≤ (6 * (|M| + 1) * ((3 * k + 1) * 3 ^ (3 * k))) * (Real.log A) ^ (3 * k + 2) *
          Real.exp (0 * Real.log A + 3 * (Real.log A) ^ γ₀) :=
    peca_X1a hu1 hHm0 hHmu hNH0 hNH1 hC₁ hFY0 hFYγ hL0 hL
  have b2 : Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
        (12 * A * (Real.log ⌊Y⌋₊ + 1) * (Real.exp 1 * 2 ^ (3 * k) / 2 ^ (nB α β A)))
      ≤ (3 * (|M| + 1) * ((3 * k + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k)) * 12 * 4 *
          (Real.exp 1 * 2 ^ (3 * k)) * 2) * A * (Real.log A) ^ (-σ) :=
    peca_X1b hu1 hHm0 hHmc hNH0 hNH2 hCk hΛa0 hΛac (by positivity) hBge hσ
  have b3 : Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
        (12 * A * (Real.log ⌊Y⌋₊ + 1) *
          (4 * ((62 * (nB α β A : ℝ)) ^ (Rf κ A + 1) / (Rf κ A + 1).factorial)))
      ≤ (3 * (|M| + 1) * ((3 * k + 1) * 3 ^ (3 * k)) * 12 * 4 * 4) * A *
          (Real.log A) ^ (3 * k + 2) * Real.exp (-(Real.log A) ^ κ) :=
    peca_X1c hu1 hHm0 hHmu hNH0 hNH1 hC₁ hΛa0 hΛau hF620 hF62
  have b4 : Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
        (4 * (C₃ * (2 * A) / (Real.log (2 * A)) ^ (2 : ℝ)))
      ≤ (3 * (|M| + 1) * ((3 * k + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k)) * 4 * (2 * C₃)) * A *
          (Real.log A) ^ (c + σ - 2) :=
    peca_X1d hu1 hHm0 hHmc hNH0 hNH2 hCk hC₃ hLu
  have b5 : Hm * ⌊Y⌋₊ * (2 * Real.sqrt (2 * A) * Real.log (2 * A))
      ≤ (24 * (|M| + 1)) * (Real.log A) ^ 2 *
          Real.exp (1 / 2 * Real.log A + 3 * (Real.log A) ^ γ₀) :=
    peca_X2 hu1 hHm0 hHmu hFY0 hFYγ hS0 hS hL0 hL
  have b6 : (2 : ℝ) ^ (nB α β A) * (((t1f A + 1 - t0f A : ℕ) : ℝ) * (Pf A) *
        (2 * (((Finset.Icc (-2 : ℤ) (jmaxf β k A)).card : ℝ) *
          Real.sqrt (5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K * (A : ℝ) ^ 2 *
            (Real.log A) ^ (-(60 : ℝ))))))
      ≤ (6 * (2 * k + 4) * Real.sqrt (2880 * (|M| + 1) ^ 2 * K)) * A / (Real.log A) ^ 14 :=
    peca_Y1 hu1 hHm0 hHmu hΛb0 hΛbu hK hBu hnT0 hnT hP0 hPu hJ0 hJ
  have b7 : (2 : ℝ) ^ (nB α β A) * (Real.log (2 * A) * Hm *
        (24 * A * (1 + Real.log ⌊Y⌋₊) * ((t1f A + 1 - t0f A : ℕ) : ℝ) / (Pf A)))
      ≤ (3456 * (|M| + 1)) * A / (Real.log A) ^ 5 :=
    peca_Y2a hu1 hHm0 hHmu hΛb0 hΛbu hBu hnT0 hnT hPge hL0 hL
  have b8 : (2 : ℝ) ^ (nB α β A) * (Real.log (2 * A) * Hm *
        (8 * ((1 + Real.log ⌊Y⌋₊) + ⌊Y⌋₊) * 2 ^ (t1f A + 1)))
      ≤ (1920 * (|M| + 1)) * (Real.log A) ^ 4 *
          Real.exp (49 / 50 * Real.log A + 3 * (Real.log A) ^ γ₀) :=
    peca_Y2b hu1 hHm0 hHmu hΛb0 hΛbu hBu hL0 hL hFY0 hFYγ hEγ hT0 hT
  have b9 : (2 : ℝ) ^ (nB α β A) * (2 * Hm * Real.log (2 * A) *
        (8 * A * (1 + Real.log (2 * A)) * (62 * (nB α β A : ℝ) / Plowf α A) *
          (1 + Real.log ⌊Y⌋₊)))
      ≤ (142848 * (|M| + 1)) * A * (Real.log A) ^ 6 * Real.exp (-(Real.log A) ^ α) :=
    peca_Y3a hu1 hHm0 hHmu hΛb0 hΛbu hBu hL0 hL hBn0 hBn
  have b10 : (2 : ℝ) ^ (nB α β A) * (2 * Hm * Real.log (2 * A) *
        (4 * Real.sqrt (2 * A) * Pmaxf β A * ⌊Y⌋₊))
      ≤ (96 * (|M| + 1)) * (Real.log A) ^ 3 *
          Real.exp (1 / 2 * Real.log A + 4 * (Real.log A) ^ γ₀) := by
    refine (peca_Y3b hu1 hHm0 hHmu hBu hL0 hL hS0 hS hPm0 hPmE hFY0 hFYc).trans ?_
    apply exp_K3 (by positivity) hu0
    have := rpow_le_rpow_exp hu1 hβγ
    linarith
  have b11 : (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
        (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
        (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log ((W0f A ^ 2 : ℕ) : ℝ)) *
          ((∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) ^ (Rf κ A + 1) / (Rf κ A + 1).factorial))
      ≤ (240 * (|M| + 1)) * A * (Real.log A) ^ 6 * Real.exp (-(Real.log A) ^ κ) :=
    peca_Z1a hu1 hG0 hG hΛb0 hΛbu (by linarith) hLQ hFmz0 hFmz
  have b12 : (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
        (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
        (2 * ⌊Y⌋₊ * ((W0f A ^ 2 : ℕ) : ℝ) * ((Pz (zz ζ A)).card : ℝ) ^ (Rf κ A + 1))
      ≤ (30 * (|M| + 1)) * (Real.log A) ^ 4 *
          Real.exp (1 / 25 * Real.log A + 5 * (Real.log A) ^ γ₀) := by
    refine (peca_Z1b hu1 hG0 hG hFY0 hFYγ hWsq0 hWsq hπ0 hπ).trans ?_
    apply exp_K3 (by positivity) hu0
    linarith
  have b13 : (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
        (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
        (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log ((W0f A ^ 2 : ℕ) : ℝ)) *
          Real.exp (∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) *
          ((∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), (1 : ℝ) / p) ^ (Rf κ A + 1) /
            (Rf κ A + 1).factorial))
      ≤ (240 * Real.exp 40 * (|M| + 1)) * A * (Real.log A) ^ 7 * Real.exp (-(Real.log A) ^ κ) :=
    peca_Z2a hu1 hG0 hG hΛb0 hΛbu (by linarith) hLQ hX0 hX hFs0 hFs
  have b14 : (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
        (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
        (2 * ⌊Y⌋₊ * ((W0f A ^ 2 : ℕ) : ℝ) *
          (((Rf κ A : ℝ) + 1) * (((Pz (zz ζ A)).card : ℝ) + 1) ^ (Rf κ A)) *
          (((Finset.Icc 1 (nB α β A)).biUnion (Pint α A)).card : ℝ) ^ (Rf κ A + 1))
      ≤ (60 * (|M| + 1)) * (Real.log A) ^ 5 *
          Real.exp (1 / 25 * Real.log A + 7 * (Real.log A) ^ γ₀) := by
    refine (peca_Z2b hu1 hG0 hG hFY0 hFYγ hWsq0 hWsq hR10 hR1 hπ'0 hπ'
      hcP0 hcP2).trans ?_
    apply exp_K3 (by positivity) hu0
    linarith
  have b15 : (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
        (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
        (2 * K₂ * (2 * A + 2) * (1 + Real.log ⌊Y⌋₊) / (Real.log (A / Y)) ^ (20 : ℝ))
      ≤ (360 * 2 ^ 20 * (|M| + 1) * K₂) * A / (Real.log A) ^ 15 :=
    peca_Z3 (by omega) hu1 hG0 hG hΛb0 hΛbu hK₂ hLAY
  have hsplit : cotaBloco α β ζ κ k K K₂ C₃ A Y Hm
      = Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) * (⌊Y⌋₊ * Real.log (2 * A))
        + Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
            (12 * A * (Real.log ⌊Y⌋₊ + 1) * (Real.exp 1 * 2 ^ (3 * k) / 2 ^ (nB α β A)))
        + Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
            (12 * A * (Real.log ⌊Y⌋₊ + 1) *
              (4 * ((62 * (nB α β A : ℝ)) ^ (Rf κ A + 1) / (Rf κ A + 1).factorial)))
        + Hm * ((3 * k + 1) * ((nB α β A : ℝ) + 1) ^ (3 * k)) *
            (4 * (C₃ * (2 * A) / (Real.log (2 * A)) ^ (2 : ℝ)))
        + Hm * ⌊Y⌋₊ * (2 * Real.sqrt (2 * A) * Real.log (2 * A))
        + (2 : ℝ) ^ (nB α β A) * (((t1f A + 1 - t0f A : ℕ) : ℝ) * (Pf A) *
            (2 * (((Finset.Icc (-2 : ℤ) (jmaxf β k A)).card : ℝ) *
              Real.sqrt (5 * Hm ^ 2 * (1 + Real.log ⌊Y⌋₊) ^ 3 * K * (A : ℝ) ^ 2 *
                (Real.log A) ^ (-(60 : ℝ))))))
        + (2 : ℝ) ^ (nB α β A) * (Real.log (2 * A) * Hm *
            (24 * A * (1 + Real.log ⌊Y⌋₊) * ((t1f A + 1 - t0f A : ℕ) : ℝ) / (Pf A)))
        + (2 : ℝ) ^ (nB α β A) * (Real.log (2 * A) * Hm *
            (8 * ((1 + Real.log ⌊Y⌋₊) + ⌊Y⌋₊) * 2 ^ (t1f A + 1)))
        + (2 : ℝ) ^ (nB α β A) * (2 * Hm * Real.log (2 * A) *
            (8 * A * (1 + Real.log (2 * A)) * (62 * (nB α β A : ℝ) / Plowf α A) *
              (1 + Real.log ⌊Y⌋₊)))
        + (2 : ℝ) ^ (nB α β A) * (2 * Hm * Real.log (2 * A) *
            (4 * Real.sqrt (2 * A) * Pmaxf β A * ⌊Y⌋₊))
        + (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
            (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
            (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log ((W0f A ^ 2 : ℕ) : ℝ)) *
              ((∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) ^ (Rf κ A + 1) / (Rf κ A + 1).factorial))
        + (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
            (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
            (2 * ⌊Y⌋₊ * ((W0f A ^ 2 : ℕ) : ℝ) * ((Pz (zz ζ A)).card : ℝ) ^ (Rf κ A + 1))
        + (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
            (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
            (4 * A * (1 + Real.log ⌊Y⌋₊) * (1 + Real.log ((W0f A ^ 2 : ℕ) : ℝ)) *
              Real.exp (∑ p ∈ Pz (zz ζ A), (1 : ℝ) / p) *
              ((∑ p ∈ (Finset.Icc 1 (nB α β A)).biUnion (Pint α A), (1 : ℝ) / p) ^ (Rf κ A + 1) /
                (Rf κ A + 1).factorial))
        + (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
            (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
            (2 * ⌊Y⌋₊ * ((W0f A ^ 2 : ℕ) : ℝ) *
              (((Rf κ A : ℝ) + 1) * (((Pz (zz ζ A)).card : ℝ) + 1) ^ (Rf κ A)) *
              (((Finset.Icc 1 (nB α β A)).biUnion (Pint α A)).card : ℝ) ^ (Rf κ A + 1))
        + (2 : ℝ) ^ (nB α β A) * 2 ^ (nB α β A) *
            (2 * Real.log (2 * A) + 3 * Real.log (W0f A)) * Hm *
            (2 * K₂ * (2 * A + 2) * (1 + Real.log ⌊Y⌋₊) / (Real.log (A / Y)) ^ (20 : ℝ)) := by
    unfold cotaBloco TIIU TIU
    ring
  rw [hsplit]
  unfold Ktot
  linarith [b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]

end CotaDoVazamento

#print axioms CotaDoVazamento.rhs_le
