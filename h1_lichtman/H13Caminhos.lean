/-
# Caminhos de tuplas com somas de linha limitadas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3, bloco 2: a soma em (t, g) de `h96_uniforme`.

DEFINIÇÕES
  nenhuma nova.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `soma_cons` : Σ_{f ∈ S^{n+1}} F(f) = Σ_{a ∈ S} Σ_{r ∈ S^n} F(a :: r).
  * `caminho_le` : (Q ≥ 0 em S, ρ ≥ 0, Σ_{y ∈ S} Q(x, y) ≤ ρ para x ∈ S, φ ≥ 0 em S)
        Σ_{f ∈ S^{N+1}} φ(f₀)·∏_e Q(f_e, f_{e+1}) ≤ (Σ_S φ)·ρ^N.
  * `caminho_le_card` : o caso φ = 1, ≤ #S·ρ^N.
  * `HsC_nonneg`.
  * `soma_tuplas` : (L ≥ 1, A₀ > 0, Y > 0, D > 0, ρ ≥ 0, Σ_{t' ∈ Tup} Σ_l kerA(t, t', l) ≤ ρ para t ∈ Tup)
        Σ_{t ∈ Tup^{N+1}} Σ_g ∏_e (513·Σ_{|n| ≤ M} ‖K(t_e, t_{e+1}, g_e, −n)‖) ≤ #Tup·(513·H_s·ρ)^N.

HIPÓTESES (não provadas aqui)
  * A soma de linha de kerA (≤ ρ) fica como hipótese de `soma_tuplas`.

DE ONDE VÊM AS HIPÓTESES
  * A soma de linha de kerA é a parte em tuplas das linhas cruas (`linha_transK`, sem memória).
-/
import H13SomaDet
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Caminhos num conjunto finito -/

section Caminho

variable {T : Type*} [DecidableEq T]

/-- A soma sobre `S^{n+1}` pela primeira coordenada. -/
theorem soma_cons (S : Finset T) {n : ℕ} (F : (Fin (n + 1) → T) → ℝ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S), F f =
      ∑ a ∈ S, ∑ r ∈ Fintype.piFinset (fun _ : Fin n => S), F (Fin.cons a r) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun f => (f 0, Fin.tail f)) (fun p => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    have hf' := Fintype.mem_piFinset.mp hf
    exact Finset.mem_product.mpr ⟨hf' 0, Fintype.mem_piFinset.mpr (fun i => hf' i.succ)⟩
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hp
    have h2' := Fintype.mem_piFinset.mp h2
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using h1
    · simpa using h2' j
  · intro f _; exact Fin.cons_self_tail f
  · intro p _; simp
  · intro f _; rw [Fin.cons_self_tail]

/-- **Caminhos com somas de linha ≤ ρ**: `Σ_f φ(f₀)·∏_e Q(f_e, f_{e+1}) ≤ (Σ_S φ)·ρ^N`. -/
theorem caminho_le (S : Finset T) (Q : T → T → ℝ) (hQ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ Q x y) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hrow : ∀ x ∈ S, ∑ y ∈ S, Q x y ≤ ρ) (N : ℕ) :
    ∀ φ : T → ℝ, (∀ x ∈ S, 0 ≤ φ x) →
      ∑ f ∈ Fintype.piFinset (fun _ : Fin (N + 1) => S),
        φ (f 0) * ∏ e : Fin N, Q (f e.castSucc) (f e.succ) ≤ (∑ x ∈ S, φ x) * ρ ^ N := by
  induction N with
  | zero =>
    intro φ _
    rw [soma_cons]
    simp
  | succ N ih =>
    intro φ hφ
    rw [soma_cons]
    have e1 : ∀ a ∈ S, ∑ r ∈ Fintype.piFinset (fun _ : Fin (N + 1) => S),
        φ ((Fin.cons a r : Fin (N + 2) → T) 0) *
          ∏ e : Fin (N + 1), Q ((Fin.cons a r : Fin (N + 2) → T) e.castSucc)
            ((Fin.cons a r : Fin (N + 2) → T) e.succ) =
        ∑ r ∈ Fintype.piFinset (fun _ : Fin (N + 1) => S),
          (φ a * Q a (r 0)) * ∏ e : Fin N, Q (r e.castSucc) (r e.succ) := by
      intro a _
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.castSucc_zero, Fin.cons_succ, ← Fin.succ_castSucc]
      ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    set ψ : T → ℝ := fun y => ∑ a ∈ S, φ a * Q a y with hψ
    have e2 : ∑ r ∈ Fintype.piFinset (fun _ : Fin (N + 1) => S), ∑ a ∈ S,
        (φ a * Q a (r 0)) * ∏ e : Fin N, Q (r e.castSucc) (r e.succ) =
        ∑ r ∈ Fintype.piFinset (fun _ : Fin (N + 1) => S),
          ψ (r 0) * ∏ e : Fin N, Q (r e.castSucc) (r e.succ) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [hψ]; simp only; rw [Finset.sum_mul]
    rw [e2]
    have hψ0 : ∀ y ∈ S, 0 ≤ ψ y := fun y hy =>
      Finset.sum_nonneg (fun a ha => mul_nonneg (hφ a ha) (hQ a ha y hy))
    refine le_trans (ih ψ hψ0) ?_
    have hs : ∑ y ∈ S, ψ y ≤ (∑ x ∈ S, φ x) * ρ := by
      rw [hψ]; simp only
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum (fun a ha => ?_)
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hrow a ha) (hφ a ha)
    rw [pow_succ]
    calc (∑ y ∈ S, ψ y) * ρ ^ N ≤ ((∑ x ∈ S, φ x) * ρ) * ρ ^ N :=
          mul_le_mul_of_nonneg_right hs (pow_nonneg hρ N)
      _ = (∑ x ∈ S, φ x) * (ρ ^ N * ρ) := by ring

/-- Com `φ = 1`: `Σ_f ∏_e Q(f_e, f_{e+1}) ≤ #S·ρ^N`. -/
theorem caminho_le_card (S : Finset T) (Q : T → T → ℝ) (hQ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ Q x y) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hrow : ∀ x ∈ S, ∑ y ∈ S, Q x y ≤ ρ) (N : ℕ) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin (N + 1) => S), ∏ e : Fin N, Q (f e.castSucc) (f e.succ)
      ≤ (S.card : ℝ) * ρ ^ N := by
  have h := caminho_le S Q hQ hρ hrow N (fun _ => 1) (fun _ _ => zero_le_one)
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  exact h

end Caminho

namespace DadosOp

variable {O : DadosOp}

theorem HsC_nonneg (hL : 1 ≤ O.L) (hY : 0 < O.Y) : 0 ≤ O.HsC := by
  unfold HsC
  have : 0 ≤ O.L ^ (3 * O.A₀) := Real.rpow_nonneg (by linarith) _
  positivity

/-- **A soma das tuplas ao longo do passeio**: com somas de linha `Σ_{t'} Σ_l kerA(t, t', l) ≤ ρ`,
`Σ_t Σ_g ∏_e (513·Σ_{|n| ≤ M} ‖K(t_e, t_{e+1}, g_e, −n)‖) ≤ #Tup·(513·H_s·ρ)^N`. -/
theorem soma_tuplas (hL : 1 ≤ O.L) (hA0 : 0 < O.A₀) (hY : 0 < O.Y) {Dd : ℝ} (hD : 0 < Dd)
    {N : ℕ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ t ∈ O.Tup (O.nA + 1), ∑ t' ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1),
      O.kerA Dd t t' l ≤ ρ) (M : ℤ) :
    ∑ t ∈ Fintype.piFinset (fun _ : Fin (N + 1) => O.Tup (O.nA + 1)),
      ∑ g : Fin N → (O.J → Fin (O.nA + 1)), ∏ e : Fin N,
        (513 * ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖)
      ≤ ((O.Tup (O.nA + 1)).card : ℝ) * (513 * O.HsC * ρ) ^ N := by
  classical
  have hH0 := HsC_nonneg hL hY
  set Q : (O.J → Fin (O.nA + 1) → ℕ) → (O.J → Fin (O.nA + 1) → ℕ) → ℝ :=
    fun x y => ∑ l : O.J → Fin (O.nA + 1), 513 * (O.kerA Dd x y l * O.HsC) with hQdef
  have s1 : ∀ t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ),
      ∑ g : Fin N → (O.J → Fin (O.nA + 1)), ∏ e : Fin N,
        (513 * ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖)
      ≤ ∏ e : Fin N, Q (t e.castSucc) (t e.succ) := by
    intro t
    calc ∑ g : Fin N → (O.J → Fin (O.nA + 1)), ∏ e : Fin N,
          (513 * ∑ n ∈ Finset.Icc (-M) M, ‖O.KwTZ Dd (t e.castSucc) (t e.succ) (g e) (-n)‖)
        ≤ ∑ g : Fin N → (O.J → Fin (O.nA + 1)), ∏ e : Fin N,
          (513 * (O.kerA Dd (t e.castSucc) (t e.succ) (g e) * O.HsC)) := by
          refine Finset.sum_le_sum (fun g _ => Finset.prod_le_prod₀ (fun e _ => ?_) (fun e _ => ?_))
          · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
          · exact mul_le_mul_of_nonneg_left (soma_n_KwTZ hL hA0 hY hD _ _ _ M) (by norm_num)
      _ = ∏ e : Fin N, Q (t e.castSucc) (t e.succ) := by
          rw [hQdef]
          simp only
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine le_trans (Finset.sum_le_sum (fun t _ => s1 t)) ?_
  refine caminho_le_card (O.Tup (O.nA + 1)) Q (fun x _ y _ => ?_) (by positivity) (fun x hx => ?_) N
  · exact Finset.sum_nonneg (fun l _ => mul_nonneg (by norm_num)
      (mul_nonneg (kerA_nonneg Dd x y l) hH0))
  · rw [hQdef]
    simp only
    calc ∑ y ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1), 513 * (O.kerA Dd x y l * O.HsC)
        = 513 * O.HsC * ∑ y ∈ O.Tup (O.nA + 1), ∑ l : O.J → Fin (O.nA + 1), O.kerA Dd x y l := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          ring
      _ ≤ 513 * O.HsC * ρ := mul_le_mul_of_nonneg_left (hrow x hx) (by positivity)

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.soma_tuplas
