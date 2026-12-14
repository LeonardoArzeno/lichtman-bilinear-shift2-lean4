/-
# A soma das constantes dos passeios relativos, sem o número de bases   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2: Σ_{H ∈ HH} ‖C_H‖ pelas arestas,
  sem multiplicar pelo número de bases.

DEFINIÇÕES
  * `codH D K' H = (celH, e ↦ (det(w_e, w_{e+1}), ⌊32·τ_{celH/K'}(w_{e+1})⌋))` : o código de H.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `promoFZ_mem` : 0 ≤ fator de promoção ≤ 1.
  * `CH_norm_le` : ‖C_H‖ ≤ ∏_e ‖K(t_e, t_{e+1}, g_e, −det(w_e, w_{e+1}))‖.
  * `codH_inj` : (HipSup, Y > 0, A > 0, N_y > 0, K' > 0, 32·4608·N·D·Y ≤ K') em HH, com C_H ≠ 0 e as
    mesmas tuplas, o código determina H.
  * `soma_CH` : (as mesmas hipóteses)
        Σ_{H ∈ HH} ‖C_H‖ ≤ (K'+1)·Σ_{t ∈ Tup^{N+1}} Σ_g ∏_e (513·Σ_{|n| ≤ ⌈18·D·Y⌉} ‖K(t_e, t_{e+1}, g_e, −n)‖).

HIPÓTESES (não provadas aqui)
  * `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Dados de Lichtman §§9–11.
-/
import H13RetaCelula
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A norma de `C_H` pelas arestas -/

theorem promoFZ_mem {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (w : Fin (N + 1) → ℤ × ℤ) (e : Fin N) (i : O.J) :
    0 ≤ O.promoFZ t g w e i ∧ O.promoFZ t g w e i ≤ 1 := by
  classical
  unfold promoFZ
  split_ifs <;> norm_num

/-- `‖C_H‖ ≤ ∏_e ‖K(t_e, t_{e+1}, g_e, −det(w_e, w_{e+1}))‖`. -/
theorem CH_norm_le (Dd : ℝ) {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (w : Fin (N + 1) → ℤ × ℤ) :
    ‖O.CH Dd t g w‖ ≤ ∏ e : Fin N,
      ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-detZ (w e.castSucc) (w e.succ))‖ := by
  classical
  have hP0 : 0 ≤ ∏ e : Fin N,
      ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-detZ (w e.castSucc) (w e.succ))‖ :=
    Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  unfold CH
  by_cases hc : ∀ e : Fin N, compat (g e) (t e.castSucc) (t e.succ)
  · rw [if_pos hc, norm_mul, norm_mul, norm_prod]
    have hi1 : ‖(if w 0 = (1, 0) then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have hi2 : ‖(if w (Fin.last N) = (1, 0) then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    have hp : ∏ e : Fin N, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e)
        (-detZ (w e.castSucc) (w e.succ)) * ((∏ i : O.J, O.promoFZ t g w e i : ℝ) : ℂ)‖ ≤
        ∏ e : Fin N, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-detZ (w e.castSucc) (w e.succ))‖ := by
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun e _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have a0 : 0 ≤ ∏ i : O.J, O.promoFZ t g w e i :=
        Finset.prod_nonneg (fun i _ => (promoFZ_mem t g w e i).1)
      have a1 : ∏ i : O.J, O.promoFZ t g w e i ≤ 1 :=
        Finset.prod_le_one₀ (fun i _ => (promoFZ_mem t g w e i).1)
          (fun i _ => (promoFZ_mem t g w e i).2)
      rw [abs_of_nonneg a0]
      exact mul_le_of_le_one_right (norm_nonneg _) a1
    have hq0 : 0 ≤ ∏ e : Fin N, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e)
        (-detZ (w e.castSucc) (w e.succ)) * ((∏ i : O.J, O.promoFZ t g w e i : ℝ) : ℂ)‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    calc _ ≤ 1 * 1 * ∏ e : Fin N, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e)
          (-detZ (w e.castSucc) (w e.succ)) * ((∏ i : O.J, O.promoFZ t g w e i : ℝ) : ℂ)‖ :=
          mul_le_mul (mul_le_mul hi1 hi2 (norm_nonneg _) zero_le_one) le_rfl hq0 (by norm_num)
      _ ≤ _ := by rw [one_mul, one_mul]; exact hp
  · rw [if_neg hc, norm_zero]; exact hP0

/-! ## 2. O código de um passeio relativo e a sua injetividade -/

section defsCod
variable (O)

/-- **O código** de um passeio relativo: célula, determinantes e pisos de `32·τ`. -/
noncomputable def codH (Dd : ℝ) {N : ℕ} (K' : ℕ) (H : O.RelW N) : ℕ × (Fin N → ℤ × ℤ) :=
  (O.celH Dd K' H, fun e => (detZ (H.1 e.castSucc) (H.1 e.succ),
    ⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ)⌋))

end defsCod

/-- **O código é injetivo** nos passeios relativos de `HH` com `C_H ≠ 0` e as mesmas tuplas. -/
theorem codH_inj (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (hY : 0 < O.Y) (hA : 0 < Dd * O.Y * O.M)
    (hB : 0 < O.N) {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * N * Dd * O.Y) ≤ K')
    {H H' : O.RelW N} (hH : H ∈ O.HH Dd N) (hH' : H' ∈ O.HH Dd N)
    (hC : O.CH Dd H.2.1 H.2.2 H.1 ≠ 0) (hC' : O.CH Dd H'.2.1 H'.2.2 H'.1 ≠ 0)
    (h2 : H.2 = H'.2) (hc : O.codH Dd K' H = O.codH Dd K' H') : H = H' := by
  have had := admH_de_HH hH
  have hcel : O.celH Dd K' H = O.celH Dd K' H' := congrArg Prod.fst hc
  have hcod : ∀ e : Fin N, detZ (H.1 e.castSucc) (H.1 e.succ) = detZ (H'.1 e.castSucc) (H'.1 e.succ) ∧
      ⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ)⌋ =
        ⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H'.1 e.succ)⌋ := by
    intro e
    have := congrFun (congrArg Prod.snd hc) e
    unfold codH at this
    rw [← hcel] at this
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
  have htau := (tau_cel HS hY hA hB hH hC hK' hW).2
  have hw : ∀ j, H.1 j = H'.1 j := by
    intro j
    induction j using Fin.induction with
    | zero => rw [(CH_ne hC).1, (CH_ne hC').1]
    | succ e ih =>
      obtain ⟨hd, hf⟩ := hcod e
      have hd' : detZ (H.1 e.castSucc) (H.1 e.succ) = detZ (H.1 e.castSucc) (H'.1 e.succ) := by
        rw [hd, ih]
      obtain ⟨k, k1, k2⟩ := reta_det (had.2 e.castSucc) hd'
      have hx := tauR_reta ((O.celH Dd K' H : ℝ) / K') k1 k2
      have hk := piso_separa (htau e.castSucc).1 hx hf
      rw [hk] at k1 k2
      simp only [zero_mul, add_zero] at k1 k2
      exact Prod.ext k1 k2
  exact Prod.ext (funext hw) h2

/-! ## 3. A soma das constantes sem o número de bases -/

/-- **`Σ_H ‖C_H‖` pelas arestas**: com `32·4608·N·D·Y ≤ K'`,
`Σ_{H ∈ HH} ‖C_H‖ ≤ (K'+1)·Σ_{t,g} ∏_e (513·Σ_{|n| ≤ ⌈18DY⌉} ‖K(t_e, t_{e+1}, g_e, −n)‖)`. -/
theorem soma_CH (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (hY : 0 < O.Y) (hA : 0 < Dd * O.Y * O.M)
    (hB : 0 < O.N) {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * N * Dd * O.Y) ≤ K') :
    ∑ H ∈ O.HH Dd N, ‖O.CH Dd H.2.1 H.2.2 H.1‖ ≤
      ((K' : ℝ) + 1) * ∑ t ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)),
        ∑ g : Fin N → (O.J → Fin (O.nA + 1)), ∏ e : Fin N,
          (513 * ∑ n ∈ Finset.Icc (-⌈18 * Dd * O.Y⌉) ⌈18 * Dd * O.Y⌉,
            ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖) := by
  classical
  set M := ⌈18 * Dd * O.Y⌉ with hM
  set S := (O.HH Dd N).filter (fun H => O.CH Dd H.2.1 H.2.2 H.1 ≠ 0) with hS
  let F : (Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) → (Fin N → (O.J → Fin (O.nA + 1))) →
      Fin N → ℤ → ℝ := fun t g e n => ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖
  let φ : O.RelW N → ((Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) × (Fin N → (O.J → Fin (O.nA + 1)))) ×
      (ℕ × (Fin N → ℤ × ℤ)) := fun H => ((H.2.1, H.2.2), O.codH Dd K' H)
  let G : ((Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) × (Fin N → (O.J → Fin (O.nA + 1)))) ×
      (ℕ × (Fin N → ℤ × ℤ)) → ℝ := fun z => ∏ e : Fin N, F z.1.1 z.1.2 e (z.2.2 e).1
  set T := (Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)) ×ˢ
      (Finset.univ : Finset (Fin N → (O.J → Fin (O.nA + 1))))) ×ˢ
      (Finset.range (K' + 1) ×ˢ
        Fintype.piFinset (fun _ : Fin N => Finset.Icc (-M) M ×ˢ Finset.Icc (1 : ℤ) 513)) with hT
  have hG0 : ∀ z, 0 ≤ G z := fun z => Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have s1 : ∑ H ∈ O.HH Dd N, ‖O.CH Dd H.2.1 H.2.2 H.1‖ = ∑ H ∈ S, ‖O.CH Dd H.2.1 H.2.2 H.1‖ :=
    (Finset.sum_filter_of_ne (s := O.HH Dd N) (f := fun H : O.RelW N => ‖O.CH Dd H.2.1 H.2.2 H.1‖) (p := fun H : O.RelW N => O.CH Dd H.2.1 H.2.2 H.1 ≠ 0) (fun H _ h hc => h (by rw [hc, norm_zero]))).symm
  have s2 : ∑ H ∈ S, ‖O.CH Dd H.2.1 H.2.2 H.1‖ ≤ ∑ H ∈ S, G (φ H) :=
    Finset.sum_le_sum (fun H _ => CH_norm_le Dd _ _ _)
  have hinj : Set.InjOn φ S := by
    intro H hH H' hH' he
    have hH1 := Finset.mem_filter.mp hH
    have hH1' := Finset.mem_filter.mp hH'
    have e1 : (H.2.1, H.2.2) = (H'.2.1, H'.2.2) := congrArg Prod.fst he
    have e2 : O.codH Dd K' H = O.codH Dd K' H' := congrArg Prod.snd he
    exact codH_inj HS hY hA hB hK' hW hH1.1 hH1'.1 hH1.2 hH1'.2 e1 e2
  have s3 : ∑ H ∈ S, G (φ H) = ∑ z ∈ S.image φ, G z := (Finset.sum_image hinj).symm
  have hsub : S.image φ ⊆ T := by
    intro z hz
    obtain ⟨H, hH, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hHH, hC⟩ := Finset.mem_filter.mp hH
    have had := admH_de_HH hHH
    obtain ⟨hcK, htau⟩ := tau_cel HS hY hA hB hHH hC hK' hW
    refine Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr had.1,
      Finset.mem_univ _⟩, Finset.mem_product.mpr ⟨Finset.mem_range.mpr (show O.celH Dd K' H < K' + 1 by omega),
      Fintype.mem_piFinset.mpr (fun e => ?_)⟩⟩
    refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ?_, Finset.mem_Icc.mpr ?_⟩
    · have hd := KwTZ_det hY ((CH_ne hC).2 e)
      have hM' : 18 * Dd * O.Y ≤ (M : ℝ) := Int.le_ceil _
      show -M ≤ detZ (H.1 e.castSucc) (H.1 e.succ) ∧ detZ (H.1 e.castSucc) (H.1 e.succ) ≤ M
      push_cast at hd
      rw [abs_neg, abs_le] at hd
      constructor
      · have : (-(M : ℝ)) ≤ (detZ (H.1 e.castSucc) (H.1 e.succ) : ℝ) := by linarith [hd.1]
        exact_mod_cast this
      · have : (detZ (H.1 e.castSucc) (H.1 e.succ) : ℝ) ≤ (M : ℝ) := by linarith [hd.2]
        exact_mod_cast this
    · obtain ⟨t1, t2⟩ := htau e.succ
      show 1 ≤ ⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ)⌋ ∧
        ⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ)⌋ ≤ 513
      constructor
      · exact Int.le_floor.mpr (by push_cast; linarith)
      · have h1 := Int.floor_le (32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ))
        have : ((⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ)⌋ : ℤ) : ℝ) < 514 := by
          linarith
        have : ⌊32 * tauR ((O.celH Dd K' H : ℝ) / K') (H.1 e.succ)⌋ < 514 := by exact_mod_cast this
        omega
  have s4 : ∑ z ∈ S.image φ, G z ≤ ∑ z ∈ T, G z :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun z _ _ => hG0 z)
  have hin : ∀ t g, ∑ y ∈ Fintype.piFinset (fun _ : Fin N => Finset.Icc (-M) M ×ˢ Finset.Icc (1 : ℤ) 513),
      ∏ e : Fin N, F t g e (y e).1 = ∏ e : Fin N, (513 * ∑ n ∈ Finset.Icc (-M) M, F t g e n) := by
    intro t g
    rw [← Finset.prod_univ_sum (fun _ : Fin N => Finset.Icc (-M) M ×ˢ Finset.Icc (1 : ℤ) 513)
      (fun e p => F t g e p.1)]
    refine Finset.prod_congr rfl (fun e _ => ?_)
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun n _ => ?_)
    simp only [Finset.sum_const, Int.card_Icc, nsmul_eq_mul]
    norm_num
  have s5 : ∑ z ∈ T, G z = ((K' : ℝ) + 1) * ∑ tg ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)) ×ˢ (Finset.univ : Finset (Fin N → (O.J → Fin (O.nA + 1)))),
      ∏ e : Fin N, (513 * ∑ n ∈ Finset.Icc (-M) M, F tg.1 tg.2 e n) := by
    rw [hT, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun tg htg => ?_)
    rw [Finset.sum_product]
    simp only [G]
    rw [Finset.sum_congr rfl (fun c _ => hin tg.1 tg.2), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  rw [s1]
  refine le_trans s2 (le_of_eq_of_le s3 (le_trans s4 (le_of_eq ?_)))
  rw [s5, Finset.sum_product]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.soma_CH
