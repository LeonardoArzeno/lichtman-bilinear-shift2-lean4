/-
# Caminhos de estados com memória de saídas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3: a soma em (t, g) de `soma_CH_pi`, com os pesos
  de nascimento, limitada por caminhos de estados (t, D) com somas de linha limitadas.

DEFINIÇÕES
  * `depT t l` : as saídas da tupla t na escolha l.
  * `Uent` : todas as entradas das tuplas de Tup.
  * `Sst Bm` : estados (t, D), t ∈ Tup, D ⊆ Uent, #D ≤ Bm.
  * `phiSt (t, D) = [D = ∅]·∏_{i,j} 1/(t(i,j)+1)`.
  * `Qst D (s, s') = Σ_l [D' = D ∪ depT(t, l)]·513·kerA(t, t', l)·H_s·∏_i fcD(D)(t'(i, l_i))`.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `depSet_zero`, `depSet_succ` (saídas até e+1 = saídas até e ∪ depT(t_e, g_e)),
    `card_depSet` (≤ N·k), `depS_mem_Uent`.
  * `soma_nas_estados` : (L ≥ 1, A₀ > 0, Y > 0, D > 0) Σ_{t,g} nasW·∏_e (513·Σ_n ‖K‖)
        ≤ Σ_{σ ∈ Sst^{N+1}} phiSt(σ₀)·∏_e Qst(σ_e, σ_{e+1}).
  * `soma_nas_le` : (as mesmas, ρM ≥ 0, linha com memória
        Σ_{t' ∈ Tup} Σ_l kerA(t, t', l)·∏_i fcD(D)(t'(i, l_i)) ≤ ρM para t ∈ Tup, #D ≤ N·k)
        Σ_{t,g} nasW·∏_e (513·Σ_n ‖K‖) ≤ (Σ_{t ∈ Tup} ∏_{i,j} 1/(t(i,j)+1))·(513·H_s·ρM)^N.

HIPÓTESES (não provadas aqui)
  * A linha com memória (≤ ρM) fica como hipótese de `soma_nas_le`.

DE ONDE VÊM AS HIPÓTESES
  * A linha com memória é a parte em tuplas de `linha_transM` (Lichtman (11.8)), com fcD no lugar
    de fcB.
-/
import H13SomaCHPi
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A memória de saídas passo a passo -/

/-- As saídas de uma tupla `t` na escolha `l`. -/
noncomputable def depT (t : O.J → Fin (O.nA + 1) → ℕ) (l : O.J → Fin (O.nA + 1)) : Finset ℕ :=
  Finset.univ.image (fun i : O.J => t i (l i))

theorem depSet_zero {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) : depSet t g 0 = ∅ := by
  unfold depSet
  simp

theorem depSet_succ {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (e : Fin N) :
    depSet t g (e.1 + 1) = depSet t g e.1 ∪ depT (t e.castSucc) (g e) := by
  ext p
  unfold depSet depT
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_union]
  constructor
  · rintro ⟨e₀, he, i, hi⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp he with h | h
    · exact Or.inl ⟨e₀, h, i, hi⟩
    · have : e₀ = e := Fin.ext h
      subst this
      exact Or.inr ⟨i, hi⟩
  · rintro (⟨e₀, he, i, hi⟩ | ⟨i, hi⟩)
    · exact ⟨e₀, by omega, i, hi⟩
    · exact ⟨e, by omega, i, hi⟩

theorem card_depSet {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (e : ℕ) : (depSet t g e).card ≤ N * O.J.card := by
  unfold depSet
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ e₀ ∈ Finset.univ.filter (fun e₀ : Fin N => e₀.1 < e),
        (Finset.univ.image (fun i : O.J => depS t g e₀ i)).card
      ≤ ∑ _e₀ ∈ Finset.univ.filter (fun e₀ : Fin N => e₀.1 < e), O.J.card :=
        Finset.sum_le_sum (fun e₀ _ => by
          refine le_trans Finset.card_image_le ?_
          rw [Finset.card_univ, Fintype.card_coe])
    _ ≤ ∑ _e₀ : Fin N, O.J.card :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ = N * O.J.card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

section defsSt
variable (O)

/-- Todas as entradas das tuplas de `Tup`. -/
noncomputable def Uent : Finset ℕ :=
  (O.Tup (O.nA + 1)).biUnion (fun t => Finset.univ.biUnion (fun i : O.J => Finset.univ.image (fun j => t i j)))

/-- Os estados com memória: `(t, D)` com `t ∈ Tup`, `D ⊆ Uent`, `#D ≤ Bm`. -/
noncomputable def Sst (Bm : ℕ) : Finset ((O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) :=
  O.Tup (O.nA + 1) ×ˢ (O.Uent.powerset.filter (fun D => D.card ≤ Bm))

/-- O peso inicial: `[D = ∅]·∏_{i,j} 1/(t(i,j)+1)`. -/
noncomputable def phiSt (s : (O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) : ℝ :=
  if s.2 = ∅ then ∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((s.1 i j : ℝ) + 1)) else 0

open Classical in
/-- A transição com memória. -/
noncomputable def Qst (Dd : ℝ) (s s' : (O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) : ℝ :=
  ∑ l : O.J → Fin (O.nA + 1), if s'.2 = s.2 ∪ depT s.1 l then
    513 * (O.kerA Dd s.1 s'.1 l * O.HsC) * ∏ i : O.J, fcD s.2 (s'.1 i (l i)) else 0

end defsSt

theorem depS_mem_Uent {N : ℕ} {t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)}
    (ht : ∀ j, t j ∈ O.Tup (O.nA + 1)) (g : Fin N → (O.J → Fin (O.nA + 1))) (e : ℕ) :
    depSet t g e ⊆ O.Uent := by
  intro p hp
  unfold depSet at hp
  obtain ⟨e₀, _, hp⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hp
  unfold Uent depS
  exact Finset.mem_biUnion.mpr ⟨t e₀.castSucc, ht _, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
    Finset.mem_image.mpr ⟨g e₀ i, Finset.mem_univ _, rfl⟩⟩⟩

/-! ## 2. A soma em (t, g) pelos caminhos de estados -/

theorem phi0_nonneg (t : O.J → Fin (O.nA + 1) → ℕ) :
    0 ≤ ∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t i j : ℝ) + 1)) :=
  Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

theorem phiSt_nonneg (s : (O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) : 0 ≤ O.phiSt s := by
  unfold phiSt; split_ifs
  · exact phi0_nonneg _
  · exact le_rfl

theorem Qst_nonneg (Dd : ℝ) (hL : 1 ≤ O.L) (hY : 0 < O.Y)
    (s s' : (O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) : 0 ≤ O.Qst Dd s s' := by
  classical
  unfold Qst
  refine Finset.sum_nonneg (fun l _ => ?_)
  split_ifs
  · exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (kerA_nonneg _ _ _ _) (HsC_nonneg hL hY)))
      (Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _))
  · exact le_rfl

/-- **A soma em (t, g) vira uma soma de caminhos de estados com memória.** -/
theorem soma_nas_estados (hL : 1 ≤ O.L) (hA0 : 0 < O.A₀) (hY : 0 < O.Y) {Dd : ℝ} (hD : 0 < Dd)
    {N : ℕ} (M : ℤ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)),
      ∑ g : Fin N → (O.J → Fin (O.nA + 1)), nasW t g * ∏ e : Fin N,
        (513 * ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖)
      ≤ ∑ σ ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Sst (N * O.J.card)),
          O.phiSt (σ 0) * ∏ e : Fin N, O.Qst Dd (σ e.castSucc) (σ e.succ) := by
  classical
  have hH0 := HsC_nonneg hL hY
  let σf : (Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) → (Fin N → (O.J → Fin (O.nA + 1))) →
      (Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) := fun t g j => (t j, depSet t g j.1)
  let R : (Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ) × Finset ℕ) × (Fin N → (O.J → Fin (O.nA + 1))) → ℝ :=
    fun p => O.phiSt (p.1 0) * ∏ e : Fin N,
      (if (p.1 e.succ).2 = (p.1 e.castSucc).2 ∪ depT (p.1 e.castSucc).1 (p.2 e) then
        513 * (O.kerA Dd (p.1 e.castSucc).1 (p.1 e.succ).1 (p.2 e) * O.HsC) *
          ∏ i : O.J, fcD (p.1 e.castSucc).2 ((p.1 e.succ).1 i (p.2 e i)) else 0)
  have hRHS : ∑ σ ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Sst (N * O.J.card)),
      O.phiSt (σ 0) * ∏ e : Fin N, O.Qst Dd (σ e.castSucc) (σ e.succ) =
      ∑ p ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Sst (N * O.J.card)) ×ˢ
        (Finset.univ : Finset (Fin N → (O.J → Fin (O.nA + 1)))), R p := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl (fun σ _ => ?_)
    unfold Qst
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum]
  rw [hRHS, ← Finset.sum_product']
  refine Finset.sum_le_sum_of_injOn (fun p => (σf p.1 p.2, p.2)) ?_ ?_ ?_ ?_
  · intro p _ p' _ he
    simp only [Prod.mk.injEq] at he
    have e2 : p.2 = p'.2 := he.2
    have e1 : σf p.1 p.2 = σf p'.1 p'.2 := he.1
    refine Prod.ext (funext fun j => ?_) e2
    exact congrArg Prod.fst (congrFun e1 j)
  · intro z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨h1, _⟩ := Finset.mem_product.mp hp
    have h1' := Fintype.mem_piFinset.mp h1
    refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun j => ?_), Finset.mem_univ _⟩
    unfold Sst
    refine Finset.mem_product.mpr ⟨h1' j, Finset.mem_filter.mpr ⟨?_, card_depSet _ _ _⟩⟩
    exact Finset.mem_powerset.mpr (depS_mem_Uent h1' p.2 _)
  · intro p hp
    obtain ⟨t, g⟩ := p
    have eR : R (σf t g, g) = (∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t 0 i j : ℝ) + 1))) *
        ∏ e : Fin N, (513 * (O.kerA Dd (t e.castSucc) (t e.succ) (g e) * O.HsC) *
          ∏ i : O.J, fcD (depSet t g e.1) (arrS t g e i)) := by
      simp only [R, σf]
      have h0 : depSet t g ((0 : Fin (N + 1)) : ℕ) = ∅ := by
        rw [Fin.val_zero]; exact depSet_zero t g
      unfold phiSt
      rw [if_pos h0]
      congr 1
      refine Finset.prod_congr rfl (fun e _ => ?_)
      have hs : depSet t g (e.succ : ℕ) = depSet t g (e.castSucc : ℕ) ∪ depT (t e.castSucc) (g e) := by
        rw [Fin.val_succ, Fin.coe_castSucc]; exact depSet_succ t g e
      rw [if_pos hs, Fin.coe_castSucc]
      rfl
    show nasW t g * _ ≤ R (σf t g, g)
    rw [eR]
    unfold nasW
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (phi0_nonneg _)
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun e _ => mul_nonneg
      (Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))) (fun e _ => ?_)
    have hS := soma_n_KwTZ hL hA0 hY hD (t e.castSucc) (t e.succ) (g e) M
    have hA : 0 ≤ ∏ i : O.J, fcD (depSet t g e.1) (arrS t g e i) :=
      Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _)
    have : (∏ i : O.J, fcD (depSet t g e.1) (arrS t g e i)) *
        (513 * ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖) ≤
        (∏ i : O.J, fcD (depSet t g e.1) (arrS t g e i)) *
          (513 * (O.kerA Dd (t e.castSucc) (t e.succ) (g e) * O.HsC)) :=
      mul_le_mul_of_nonneg_left (by linarith) hA
    linarith
  · intro p _ _
    exact mul_nonneg (phiSt_nonneg _) (Finset.prod_nonneg (fun e _ => by
      split_ifs
      · exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (kerA_nonneg _ _ _ _) hH0))
          (Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _))
      · exact le_rfl))

/-- **A soma em (t, g) com os pesos de nascimento**: com a linha com memória
`Σ_{t' ∈ Tup} Σ_l kerA(t, t', l)·∏_i fcD(D)(t'(i, l_i)) ≤ ρM` para `#D ≤ N·k`,
`Σ_{t,g} nasW·∏_e (513·Σ_n ‖K‖) ≤ (Σ_{t ∈ Tup} ∏_{i,j} 1/(t(i,j)+1))·(513·H_s·ρM)^N`. -/
theorem soma_nas_le (hL : 1 ≤ O.L) (hA0 : 0 < O.A₀) (hY : 0 < O.Y) {Dd : ℝ} (hD : 0 < Dd)
    {N : ℕ} (M : ℤ) {ρM : ℝ} (hρM : 0 ≤ ρM)
    (hrowM : ∀ t ∈ O.Tup (O.nA + 1), ∀ D : Finset ℕ, D.card ≤ N * O.J.card →
      ∑ t' ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1),
        O.kerA Dd t t' l * ∏ i : O.J, fcD D (t' i (l i)) ≤ ρM) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)),
      ∑ g : Fin N → (O.J → Fin (O.nA + 1)), nasW t g * ∏ e : Fin N,
        (513 * ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖)
      ≤ (∑ t ∈ O.Tup (O.nA + 1), ∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t i j : ℝ) + 1))) *
          (513 * O.HsC * ρM) ^ N := by
  classical
  have hH0 := HsC_nonneg hL hY
  refine le_trans (soma_nas_estados hL hA0 hY hD M) ?_
  have hrow : ∀ x ∈ O.Sst (N * O.J.card), ∑ y ∈ O.Sst (N * O.J.card), O.Qst Dd x y ≤
      513 * O.HsC * ρM := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hx
    have hxc := (Finset.mem_filter.mp hx2).2
    unfold Sst Qst
    rw [Finset.sum_product]
    calc ∑ t' ∈ O.Tup (O.nA + 1), ∑ D' ∈ O.Uent.powerset.filter (fun D => D.card ≤ N * O.J.card),
          ∑ l : O.J → Fin (O.nA + 1), (if (t', D').2 = x.2 ∪ depT x.1 l then
            513 * (O.kerA Dd x.1 (t', D').1 l * O.HsC) * ∏ i : O.J, fcD x.2 ((t', D').1 i (l i)) else 0)
        ≤ ∑ t' ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1),
            513 * (O.kerA Dd x.1 t' l * O.HsC) * ∏ i : O.J, fcD x.2 (t' i (l i)) := by
          refine Finset.sum_le_sum (fun t' _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_le_sum (fun l _ => ?_)
          simp only
          rw [Finset.sum_ite_eq']
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (kerA_nonneg _ _ _ _) hH0))
              (Finset.prod_nonneg (fun _ _ => fcD_nonneg _ _))
      _ = 513 * O.HsC * ∑ t' ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1),
            O.kerA Dd x.1 t' l * ∏ i : O.J, fcD x.2 (t' i (l i)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun t' _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          ring
      _ ≤ 513 * O.HsC * ρM := mul_le_mul_of_nonneg_left (hrowM x.1 hx1 x.2 hxc) (by positivity)
  refine le_trans (caminho_le (O.Sst (N * O.J.card)) (O.Qst Dd) (fun x _ y _ => Qst_nonneg Dd hL hY x y)
    (by positivity) hrow N O.phiSt (fun x _ => phiSt_nonneg x)) (le_of_eq ?_)
  congr 1
  unfold Sst phiSt
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only
  rw [Finset.sum_ite_eq']
  rw [if_pos (Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp⟩)]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.soma_nas_le
