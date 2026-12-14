/-
# A cota do vazamento num bloco é ≤ ε·A para A grande   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".

O QUE ESTÁ PROVADO (hipóteses no enunciado)
  * `Peq_Ktot` : a soma das 15 formas pequenas é o(A).
  * `bloco_eps`: para 0 < c < α, 2c < β − α, β < 1, 0 < ζ < 1, sob
        BilinearLichtman α β ζ  (núcleo bilinear de Lichtman, deslocamento 2)  e  BVMoebius,
    para todo ε > 0 e todo A grande, para todo corte h com h(k) = 0 para k ≥ Y e |h| ≤ Hm,
    1 ≤ Y ≤ exp(3(ln A)^c), Hm ≤ 3(|M|+1)(ln A)^c:
        |Σ_{A<n≤2A} Λ(n)·gV h (n+2)| ≤ ε·A.
-/
import VazamentoBlocoK
import Mathlib.Tactic

open Filter Topology MostradoresEHLonga

namespace CotaDoVazamento

local notation "Λ" => ArithmeticFunction.vonMangoldt

theorem G5 {γ γ' C : ℝ} (hγ : γ < γ') : ∀ᶠ u : ℝ in atTop, C * u ^ γ ≤ u ^ γ' := by
  have h := (tendsto_rpow_atTop (by linarith : 0 < γ' - γ)).eventually_ge_atTop (|C|)
  filter_upwards [h, eventually_gt_atTop (0 : ℝ)] with u hu hu0
  have e : u ^ γ' = u ^ (γ' - γ) * u ^ γ := by rw [← Real.rpow_add hu0]; ring_nf
  rw [e]
  have h0 : 0 ≤ u ^ γ := Real.rpow_nonneg hu0.le γ
  calc C * u ^ γ ≤ |C| * u ^ γ := mul_le_mul_of_nonneg_right (le_abs_self C) h0
    _ ≤ u ^ (γ' - γ) * u ^ γ := mul_le_mul_of_nonneg_right hu h0

theorem Peq_Ktot {c α κ γ₀ σ M K K₂ C₃ : ℝ} {k : ℕ} (hα : 0 < α) (hκ : 0 < κ) (hγ₀ : γ₀ < 1)
    (hσ0 : 0 < σ) (hcσ : c + σ < 2) (hk : 1 ≤ k) (hK : 0 ≤ K) (hK₂ : 0 ≤ K₂) (hC₃ : 0 ≤ C₃) :
    Peq (Ktot c α κ γ₀ σ M K K₂ C₃ k) := by
  have hk0 : (0 : ℝ) < 3 * k := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hCk : 0 ≤ (3 * (k : ℝ) + 1) * (2 / (σ / (3 * k)) + 1) ^ (3 * k) := by
    have h1 : 0 < σ / (3 * k) := div_pos hσ0 hk0
    have h2 : 0 < 2 / (σ / (3 * k)) + 1 := by have := div_pos two_pos h1; linarith
    positivity
  unfold Ktot
  refine Peq_add (Peq_add (Peq_add (Peq_add (Peq_add (Peq_add (Peq_add (Peq_add (Peq_add
    (Peq_add (Peq_add (Peq_add (Peq_add (Peq_add ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_)
    ?_) ?_) ?_
  · exact K3 (by positivity) (by norm_num) (by norm_num) hγ₀ (3 * k + 2)
  · exact K1 (by positivity) (by linarith)
  · exact K2 (by positivity) hκ (3 * k + 2)
  · exact K1 (by positivity) (by linarith)
  · exact K3 (by positivity) (by norm_num) (by norm_num) hγ₀ 2
  · exact K1n (by positivity) (by norm_num)
  · exact K1n (by positivity) (by norm_num)
  · exact K3 (by positivity) (by norm_num) (by norm_num) hγ₀ 4
  · exact K2 (by positivity) hα 6
  · exact K3 (by positivity) (by norm_num) (by norm_num) hγ₀ 3
  · exact K2 (by positivity) hκ 6
  · exact K3 (by positivity) (by norm_num) (by norm_num) hγ₀ 4
  · exact K2 (by positivity) hκ 7
  · exact K3 (by positivity) (by norm_num) (by norm_num) hγ₀ 5
  · exact K1n (by positivity) (by norm_num)

theorem bloco_eps {c α β ζ M : ℝ} (hc : 0 < c) (hcα : c < α) (hαβ : 2 * c < β - α)
    (hβ1 : β < 1) (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hbilL : BilinearLichtman α β ζ)
    (hBV : BVMoebius) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ A : ℕ in atTop, ∀ (h : ℕ → ℝ) (Y Hm : ℝ),
      (∀ k : ℕ, Y ≤ k → h k = 0) → (∀ k, |h k| ≤ Hm) → 1 ≤ Y →
      Y ≤ Real.exp (3 * (Real.log A) ^ c) → Hm ≤ 3 * (|M| + 1) * (Real.log A) ^ c →
      |∑ n ∈ Finset.Ioc A (2 * A), Λ n * gV h (n + 2)| ≤ ε * A := by
  intro ε hε
  set m := max β ζ with hmdef
  set γ₀ := (1 + m) / 2 with hγ₀def
  set κ := (1 - m) / 2 with hκdef
  set σ := (β - α - 2 * c) / 2 with hσdef
  have hm1 : m < 1 := max_lt hβ1 hζ1
  have hβm : β ≤ m := le_max_left _ _
  have hζm : ζ ≤ m := le_max_right _ _
  have hα0 : 0 < α := by linarith
  have hβ0 : 0 < β := by linarith
  have hm0 : 0 < m := by linarith
  have hκ0 : 0 < κ := by rw [hκdef]; linarith
  have hκ1 : κ ≤ 1 := by rw [hκdef]; linarith
  have hγ₀1 : γ₀ < 1 := by rw [hγ₀def]; linarith
  have hκζ : κ + ζ ≤ γ₀ := by rw [hκdef, hγ₀def]; linarith
  have hκβ : κ + β ≤ γ₀ := by rw [hκdef, hγ₀def]; linarith
  have hc12 : c < 1 / 2 := by linarith
  have hcγ : c ≤ γ₀ := by rw [hγ₀def]; linarith
  have hβγ : β ≤ γ₀ := by rw [hγ₀def]; linarith
  have hσ0 : 0 < σ := by rw [hσdef]; linarith
  have hcσ : c + σ < 2 := by rw [hσdef]; linarith
  obtain ⟨η, hη, k, hk, K, x₀, hK, hH1⟩ := H1inst_de hbilL
  obtain ⟨B₂, K₂, hB₂, hK₂, hTI⟩ := TI_cota' hBV (A₂ := 20) (by norm_num)
  obtain ⟨B₃, C₃, hB₃, hC₃, hbvp⟩ := BVPinst_de
  have hP := Peq_Ktot (c := c) (M := M) (K := K) (K₂ := K₂) (C₃ := C₃) hα0 hκ0 hγ₀1 hσ0 hcσ hk
    hK hK₂ hC₃.le
  have ex₀ : ∀ᶠ A : ℕ in atTop, x₀ ≤ (A : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x₀
  filter_upwards [hP ε hε, eventually_ge_atTop 4, ex₀,
    ev_log (eventually_ge_atTop (1000 : ℝ)),
    ev_log (G1 (γ := c) (θ := 1 / 400) (C := 3) (by linarith) (by norm_num) (by norm_num)),
    ev_log (G5 (γ := c) (γ' := α) (C := 3) hcα),
    ev_log (G3 (κ := α) (C := 60) hα0 (by norm_num)),
    ev_log (G3 (κ := κ) (C := 1000) hκ0 (by norm_num)),
    ev_log (G1 (γ := γ₀) (θ := 1 / 100) (C := 4) hγ₀1 (by norm_num) (by norm_num)),
    ev_log (G2 (θ := 1 / 100) (C := B₂) (by norm_num) hB₂.le),
    ev_log (G2 (θ := 1 / 100) (C := B₃) (by norm_num) hB₃.le),
    ev_log (G4 10 (θ := 1 / 50) (by norm_num) 4)]
    with A hKt hA4 hx₀ hu hc400 hcα' h60 hκ1000 hγ4 hB₂u hB₃u h10
  intro h Y Hm hY hH hY1 hYu hHmc
  have hHm0 : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
  have hll0 : 0 ≤ Real.log (Real.log A) := Real.log_nonneg (by linarith)
  have h60' : 60 * Real.log (Real.log A) ≤ (Real.log A) ^ α := by linarith
  have hc400' : 3 * (Real.log A) ^ c ≤ Real.log A / 400 := by linarith
  have hγ4' : 4 * (Real.log A) ^ γ₀ ≤ Real.log A / 100 := by linarith
  have hB₂u' : B₂ * Real.log (2 * Real.log A) ≤ Real.log A / 100 := by linarith
  have hB₃u' : B₃ * Real.log (2 * Real.log A) ≤ Real.log A / 100 := by linarith
  have h10' : 4 * (Real.log A) ^ 10 ≤ Real.exp (Real.log A / 50) := by
    have e : Real.log A / 50 = 1 / 50 * Real.log A := by ring
    rw [e]; exact h10
  have h1 := bloco_inst hc.le hα0.le (by linarith) (by linarith) hβ0.le hζ0.le hζ1.le hκ0.le
    hκζ hκβ hη hK hH1 hTI hB₂ hK₂ hB₃ hbvp hA4 hx₀ hu hc400' hcα' h60' hκ1000 hγ4' hB₂u' hB₃u'
    h10' hY hH hY1 hYu
  have h2 := rhs_le (M := M) hc.le (by linarith) hcγ hα0.le (by linarith) (by linarith) hβ1.le
    hβγ hζ0.le hζ1.le hκ0.le hκ1 hκζ hκβ hσdef hσ0 hk hK hK₂ hC₃.le hA4 hu hc400' hcα'
    hκ1000 hY1 hYu hHm0 hHmc
  linarith

end CotaDoVazamento

#print axioms CotaDoVazamento.Peq_Ktot
#print axioms CotaDoVazamento.bloco_eps
