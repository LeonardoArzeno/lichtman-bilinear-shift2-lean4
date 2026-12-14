/-
# Os arcos maiores: o lado u' numa janela   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). O lado u' (soma sobre (f, r, s)) só precisa da cota
  trivial: |Σ_f| ≤ #Gs e valor médio do polinômio em k = rs.

DEFINIÇÕES
  conv2 W B k = Σ_{P ∈ B, P.1·P.2 = k} W(P),   img2 B = {P.1·P.2 : P ∈ B}.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `dpol_pares`  : Σ_{P ∈ B} W(P)·(P.1 P.2)^{−it} = Σ_k conv2 W B k·k^{−it}.
  * `conv2_quad`  : |W| ≤ A em B, img2 B ⊆ [1, K] ⟹ Σ_k |conv2 W B k|² ≤ A²·K(1 + log K)³.
  * `janela_Ddc`  : ∫_{s}^{s+ℓ} |Ddc|² ≤ (#Gs)²·(ℓ + 4K(1 + log K))·Lc²·K(1 + log K)³.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoF
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

/-- Coeficientes de um polinômio em pares. -/
noncomputable def conv2 (W : ℕ × ℕ → ℂ) (B : Finset (ℕ × ℕ)) (k : ℕ) : ℂ :=
  ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), W P

/-- Os produtos. -/
def img2 (B : Finset (ℕ × ℕ)) : Finset ℕ := B.image (fun P => P.1 * P.2)

theorem dpol_pares (W : ℕ × ℕ → ℂ) (B : Finset (ℕ × ℕ)) (t : ℝ) :
    ∑ P ∈ B, W P * en (P.1 * P.2) t = dpol (conv2 W B) (img2 B) t := by
  unfold dpol conv2 img2
  have hmaps : ∀ P ∈ B, P.1 * P.2 ∈ B.image (fun P => P.1 * P.2) := fun P hP => mem_image_of_mem _ hP
  rw [← sum_fiberwise_of_maps_to hmaps (fun P => W P * en (P.1 * P.2) t)]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_mul]
  refine sum_congr rfl fun P hP => ?_
  rw [(mem_filter.mp hP).2]

theorem card_fibra2 (B : Finset (ℕ × ℕ)) {k : ℕ} (hk : 1 ≤ k) :
    (B.filter (fun P => P.1 * P.2 = k)).card ≤ k.divisors.card := by
  apply card_le_card_of_injOn (fun P => P.1)
  · intro P hP
    rw [mem_coe, mem_filter] at hP
    rw [mem_coe, Nat.mem_divisors]
    exact ⟨⟨P.2, hP.2.symm⟩, by omega⟩
  · intro P hP Q hQ h
    rw [mem_coe, mem_filter] at hP hQ
    simp only at h
    have h0 : P.1 ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hP; omega
    have h2 : P.2 = Q.2 := by
      have : P.1 * P.2 = P.1 * Q.2 := by rw [hP.2, h, hQ.2]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero h0) this
    exact Prod.ext h h2

theorem conv2_quad (W : ℕ × ℕ → ℂ) (B : Finset (ℕ × ℕ)) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ P ∈ B, ‖W P‖ ≤ A) {K : ℕ} (hK : img2 B ⊆ Icc 1 K) :
    ∑ k ∈ img2 B, ‖conv2 W B k‖ ^ 2 ≤ A ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3) := by
  have hcada : ∀ k ∈ img2 B, ‖conv2 W B k‖ ^ 2 ≤ A ^ 2 * ((k.divisors.card : ℕ) : ℝ) ^ 2 := by
    intro k hk
    have hk1 : 1 ≤ k := (mem_Icc.mp (hK hk)).1
    have h1 : ‖conv2 W B k‖ ≤ A * ((k.divisors.card : ℕ) : ℝ) := by
      unfold conv2
      refine (norm_sum_le _ _).trans ?_
      calc ∑ P ∈ B.filter (fun P => P.1 * P.2 = k), ‖W P‖
          ≤ ∑ _P ∈ B.filter (fun P => P.1 * P.2 = k), A :=
            sum_le_sum fun P hP => hA P (mem_filter.mp hP).1
        _ = ((B.filter (fun P => P.1 * P.2 = k)).card : ℝ) * A := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ((k.divisors.card : ℕ) : ℝ) * A := by
            gcongr; exact_mod_cast card_fibra2 B hk1
        _ = A * ((k.divisors.card : ℕ) : ℝ) := mul_comm _ _
    calc ‖conv2 W B k‖ ^ 2 ≤ (A * ((k.divisors.card : ℕ) : ℝ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = A ^ 2 * ((k.divisors.card : ℕ) : ℝ) ^ 2 := by ring
  refine (sum_le_sum hcada).trans ?_
  rw [← mul_sum]
  gcongr
  calc ∑ k ∈ img2 B, ((k.divisors.card : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Icc 1 K, ((k.divisors.card : ℕ) : ℝ) ^ 2 :=
        sum_le_sum_of_subset_of_nonneg hK fun _ _ _ => sq_nonneg _
    _ ≤ _ := soma_tau_sq_le K

/-- O polinômio em `rs` de um `f` fixo. -/
noncomputable def Rf (D : Dados) (θ β : ℝ) (f : D.J → ℕ) (τ : ℝ) : ℂ :=
  ∑ P' ∈ D.caixa, D.Wv θ β f P' * en (P'.1 * P'.2) τ

theorem Rf_dpol (D : Dados) (θ β : ℝ) (f : D.J → ℕ) (τ : ℝ) :
    Rf D θ β f τ = dpol (conv2 (fun P' => D.Wv θ β f P') D.caixa) (img2 D.caixa) τ :=
  dpol_pares _ _ τ

theorem cont_Rf (D : Dados) (θ β : ℝ) (f : D.J → ℕ) : Continuous (Rf D θ β f) := by
  unfold Rf
  exact continuous_finsetSum _ fun P' _ => continuous_const.mul (continuous_en _)

theorem Ddc_Rf (D : Dados) (θ β : ℝ) {K : ℕ} (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) (t : ℝ) :
    D.Ddc θ β t = ∑ f ∈ D.Gs, en (aProd f) (-t) * Rf D θ β f (-t) := by
  unfold Dados.Ddc Rf
  rw [sum_product]
  refine sum_congr rfl fun f hf => ?_
  rw [mul_sum]
  refine sum_congr rfl fun P' hP' => ?_
  have hf1 : 1 ≤ aProd f := aProd_pos (Gs_sub D hf)
  have hp : 1 ≤ P'.1 * P'.2 := (mem_Icc.mp (hK P' hP')).1
  unfold Dados.uval
  rw [← en_mul hf1 hp]
  ring

theorem Ddc_quad (D : Dados) (θ β : ℝ) {K : ℕ} (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) (t : ℝ) :
    ‖D.Ddc θ β t‖ ^ 2 ≤ (D.Gs.card : ℝ) * ∑ f ∈ D.Gs, ‖Rf D θ β f (-t)‖ ^ 2 := by
  rw [Ddc_Rf D θ β hK t]
  have h1 : ‖∑ f ∈ D.Gs, en (aProd f) (-t) * Rf D θ β f (-t)‖ ≤ ∑ f ∈ D.Gs, ‖Rf D θ β f (-t)‖ := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun f _ => ?_)
    rw [norm_mul, norm_en, one_mul]
  have h2 := sq_sum_le_card_mul_sum_sq (s := D.Gs) (f := fun f => ‖Rf D θ β f (-t)‖)
  calc ‖∑ f ∈ D.Gs, en (aProd f) (-t) * Rf D θ β f (-t)‖ ^ 2
      ≤ (∑ f ∈ D.Gs, ‖Rf D θ β f (-t)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ _ := h2

theorem janela_Rf (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (θ β : ℝ) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) (f : D.J → ℕ) (s ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∫ t in s..(s + ℓ), ‖Rf D θ β f (-t)‖ ^ 2
      ≤ (ℓ + 4 * (K : ℝ) * (1 + Real.log K)) * (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)) := by
  have hL : 0 ≤ Lc := le_trans (abs_nonneg _) (hb 0)
  have himg : img2 D.caixa ⊆ Icc 1 K := by
    intro k hk; unfold img2 at hk; rw [mem_image] at hk
    obtain ⟨P, hP, rfl⟩ := hk; exact hK P hP
  have e : ∫ t in s..(s + ℓ), ‖Rf D θ β f (-t)‖ ^ 2
      = ∫ τ in (-(s + ℓ / 2) - ℓ / 2)..(-(s + ℓ / 2) + ℓ / 2), ‖Rf D θ β f τ‖ ^ 2 := by
    rw [intervalIntegral.integral_comp_neg (fun τ => ‖Rf D θ β f τ‖ ^ 2)]
    congr 1 <;> ring
  rw [e]
  simp_rw [Rf_dpol D θ β f]
  have hMV := valor_medio_janela (conv2 (fun P' => D.Wv θ β f P') D.caixa) hK1 himg
    (by linarith : (0 : ℝ) ≤ ℓ / 2) (-(s + ℓ / 2))
  refine hMV.trans ?_
  have hq := conv2_quad (fun P' => D.Wv θ β f P') D.caixa hL
    (fun P' _ => norm_Wv_le D hη0 hη1 hb θ β f P') himg
  have hlog : 0 ≤ Real.log K := Real.log_nonneg (by exact_mod_cast hK1)
  calc (2 * (ℓ / 2) + 4 * (K : ℝ) * (1 + Real.log K)) *
        ∑ n ∈ img2 D.caixa, ‖conv2 (fun P' => D.Wv θ β f P') D.caixa n‖ ^ 2
      ≤ (2 * (ℓ / 2) + 4 * (K : ℝ) * (1 + Real.log K)) *
        (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)) :=
        mul_le_mul_of_nonneg_left hq (by positivity)
    _ = _ := by ring

/-- **O lado u' numa janela.** -/
theorem janela_Ddc (D : Dados) {Lc : ℝ} (hη0 : ∀ t, 0 ≤ D.η t) (hη1 : ∀ t, D.η t ≤ 1)
    (hb : ∀ n, |D.b n| ≤ Lc) (θ β : ℝ) {K : ℕ} (hK1 : 1 ≤ K)
    (hK : ∀ P ∈ D.caixa, P.1 * P.2 ∈ Icc 1 K) (s ℓ : ℝ) (hℓ : 0 ≤ ℓ) :
    ∫ t in s..(s + ℓ), ‖D.Ddc θ β t‖ ^ 2
      ≤ (D.Gs.card : ℝ) ^ 2 * ((ℓ + 4 * (K : ℝ) * (1 + Real.log K)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3))) := by
  have hRc : ∀ f, Continuous (fun t => ‖Rf D θ β f (-t)‖ ^ 2) :=
    fun f => ((cont_Rf D θ β f).comp continuous_neg).norm.pow 2
  have hDc : Continuous (fun t => ‖D.Ddc θ β t‖ ^ 2) := (cont_Ddc D θ β).norm.pow 2
  calc ∫ t in s..(s + ℓ), ‖D.Ddc θ β t‖ ^ 2
      ≤ ∫ t in s..(s + ℓ), (D.Gs.card : ℝ) * ∑ f ∈ D.Gs, ‖Rf D θ β f (-t)‖ ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) (hDc.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_finsetSum _ fun f _ => hRc f)).intervalIntegrable _ _)
          (fun t _ => Ddc_quad D θ β hK t)
    _ = (D.Gs.card : ℝ) * ∑ f ∈ D.Gs, ∫ t in s..(s + ℓ), ‖Rf D θ β f (-t)‖ ^ 2 := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
        intro f _; exact (hRc f).intervalIntegrable _ _
    _ ≤ (D.Gs.card : ℝ) * ∑ _f ∈ D.Gs, (ℓ + 4 * (K : ℝ) * (1 + Real.log K)) *
          (Lc ^ 2 * ((K : ℝ) * (1 + Real.log K) ^ 3)) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun f _ => janela_Rf D hη0 hη1 hb θ β hK1 hK f s ℓ hℓ) (by positivity)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

end H1Lichtman

#print axioms H1Lichtman.conv2_quad
#print axioms H1Lichtman.janela_Ddc
