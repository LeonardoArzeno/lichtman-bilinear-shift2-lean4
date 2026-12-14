/-
# A soma das constantes dos passeios relativos com os pesos de nascimento   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3: Σ_H ‖C_H‖·π_H, sem o fator #base e sem
  perder os pesos 1/(p+1) (correção de `cotaH_le_U`/`h96_uniforme`).

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_CH_pi` : (HipSup, Y > 0, A > 0, N_y > 0, K' > 0, 32·4608·N·D·Y ≤ K')
        Σ_{H ∈ HH} ‖C_H‖·π_H ≤ (K'+1)·Σ_{t ∈ Tup^{N+1}} Σ_g nasW(t, g)·∏_e (513·Σ_{|n| ≤ ⌈18DY⌉} ‖K(t_e, t_{e+1}, g_e, −n)‖).

HIPÓTESES (não provadas aqui)
  * `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Dados de Lichtman §§9–11.
-/
import H13NascMemoria
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}


/-- **`Σ_H ‖C_H‖·π_H` pelas arestas, com os pesos de nascimento**: com `32·4608·N·D·Y ≤ K'`,
`Σ_{H ∈ HH} ‖C_H‖·π_H ≤ (K'+1)·Σ_{t,g} nasW(t, g)·∏_e (513·Σ_{|n| ≤ ⌈18DY⌉} ‖K(t_e, t_{e+1}, g_e, −n)‖)`. -/
theorem soma_CH_pi (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (hY : 0 < O.Y) (hA : 0 < Dd * O.Y * O.M)
    (hB : 0 < O.N) {K' : ℕ} (hK' : 0 < K') (hW : 32 * (4608 * N * Dd * O.Y) ≤ K') :
    ∑ H ∈ O.HH Dd N, ‖O.CH Dd H.2.1 H.2.2 H.1‖ * ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1)) ≤
      ((K' : ℝ) + 1) * ∑ t ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)),
        ∑ g : Fin N → (O.J → Fin (O.nA + 1)), nasW t g * ∏ e : Fin N,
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
      (ℕ × (Fin N → ℤ × ℤ)) → ℝ := fun z => nasW z.1.1 z.1.2 * ∏ e : Fin N, F z.1.1 z.1.2 e (z.2.2 e).1
  have hnas0 : ∀ (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) (g : Fin N → (O.J → Fin (O.nA + 1))),
      0 ≤ nasW t g := fun t g => mul_nonneg
    (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity)))
    (Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _)))
  set T := (Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)) ×ˢ
      (Finset.univ : Finset (Fin N → (O.J → Fin (O.nA + 1))))) ×ˢ
      (Finset.range (K' + 1) ×ˢ
        Fintype.piFinset (fun _ : Fin N => Finset.Icc (-M) M ×ˢ Finset.Icc (1 : ℤ) 513)) with hT
  have hG0 : ∀ z, 0 ≤ G z := fun z => mul_nonneg (hnas0 _ _)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
  have s1 : ∑ H ∈ O.HH Dd N, ‖O.CH Dd H.2.1 H.2.2 H.1‖ * ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1)) =
      ∑ H ∈ S, ‖O.CH Dd H.2.1 H.2.2 H.1‖ * ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1)) :=
    (Finset.sum_filter_of_ne (s := O.HH Dd N)
      (f := fun H : O.RelW N => ‖O.CH Dd H.2.1 H.2.2 H.1‖ * ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1)))
      (p := fun H : O.RelW N => O.CH Dd H.2.1 H.2.2 H.1 ≠ 0)
      (fun H _ h hc => h (by rw [hc, norm_zero, zero_mul]))).symm
  have s2 : ∑ H ∈ S, ‖O.CH Dd H.2.1 H.2.2 H.1‖ * ∏ p ∈ psH H.2.1 H.2.2, (1 / ((p : ℝ) + 1)) ≤
      ∑ H ∈ S, G (φ H) := by
    refine Finset.sum_le_sum (fun H hH => ?_)
    obtain ⟨hHH, hC⟩ := Finset.mem_filter.mp hH
    have h1 := CH_norm_le Dd H.2.1 H.2.2 H.1
    have h2 := pi_le_nasW H.2.1 H.2.2 (born_inj_HH HS hHH hC)
    show _ ≤ nasW H.2.1 H.2.2 * ∏ e : Fin N, F H.2.1 H.2.2 e ((O.codH Dd K' H).2 e).1
    have e3 : ∏ e : Fin N, F H.2.1 H.2.2 e ((O.codH Dd K' H).2 e).1 = ∏ e : Fin N,
        ‖O.KwTZ Dd (H.2.1 e.castSucc) (H.2.1 e.succ) (H.2.2 e) (-detZ (H.1 e.castSucc) (H.1 e.succ))‖ := rfl
    rw [e3, mul_comm (nasW H.2.1 H.2.2)]
    exact mul_le_mul h1 h2 (piH_nonneg _) (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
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
      nasW tg.1 tg.2 * ∏ e : Fin N, (513 * ∑ n ∈ Finset.Icc (-M) M, F tg.1 tg.2 e n) := by
    rw [hT, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun tg htg => ?_)
    rw [Finset.sum_product]
    simp only [G]
    simp_rw [← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun c _ => by rw [hin tg.1 tg.2]), Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    push_cast
    ring
  rw [s1]
  refine le_trans s2 (le_of_eq_of_le s3 (le_trans s4 (le_of_eq ?_)))
  rw [s5, Finset.sum_product]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.soma_CH_pi
