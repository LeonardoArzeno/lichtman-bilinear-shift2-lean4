/-
# O peso de nascimento de um passeio relativo pela memória de saídas   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue". Item (e) da etapa 1.3: π_H = ∏_{psH} 1/(p+1) majorado por um produto
  de fatores por aresta que só dependem do passado (para somar Σ_H ‖C_H‖·π_H por caminhos).

DEFINIÇÕES
  * `fcD D p = 1` se p ∈ D, `1/(p+1)` se não.
  * `depSet t g e` : os primos que saíram nos passos e₀ < e.
  * `nasW t g = ∏_{i,j} 1/(t₀(i,j)+1) · ∏_e ∏_i fcD(depSet e)(chegada(e, i))`.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `fcD_nonneg`, `fcD_ge` : fcD ≥ 1/(p+1) ≥ 0.
  * `pend_mem_depSet` : primo guardado antes de e ⟹ está em depSet e.
  * `pi_le_nasW` : (nascimentos com primos distintos) π_H ≤ nasW.
  * `born_inj_HH` : (HipSup, H ∈ HH, C_H ≠ 0) os nascimentos de H são primos distintos.

HIPÓTESES (não provadas aqui)
  * `HipSup` (dados).

DE ONDE VÊM AS HIPÓTESES
  * Dados de Lichtman §§9–11.
-/
import H13CotaPi
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. A memória de saídas e o peso de nascimento por aresta -/

/-- O fator de nascimento com memória `D`: `1` se `p ∈ D`, `1/(p+1)` se não. -/
noncomputable def fcD (D : Finset ℕ) (p : ℕ) : ℝ := if p ∈ D then 1 else 1 / ((p : ℝ) + 1)

theorem fcD_nonneg (D : Finset ℕ) (p : ℕ) : 0 ≤ fcD D p := by
  unfold fcD; split_ifs <;> positivity

theorem fcD_ge (D : Finset ℕ) (p : ℕ) : 1 / ((p : ℝ) + 1) ≤ fcD D p := by
  unfold fcD
  split_ifs
  · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · exact le_rfl

section defsD
variable {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) (g : Fin N → (O.J → Fin (O.nA + 1)))

/-- Os primos que saíram antes do passo `e`. -/
noncomputable def depSet (e : ℕ) : Finset ℕ :=
  (Finset.univ.filter (fun e₀ : Fin N => e₀.1 < e)).biUnion
    (fun e₀ => Finset.univ.image (fun i : O.J => depS t g e₀ i))

/-- **O peso de nascimento majorante**: entradas iniciais `1/(p+1)` e, em cada chegada,
`fcD(saídas anteriores)`. -/
noncomputable def nasW : ℝ :=
  (∏ i : O.J, ∏ j : Fin (O.nA + 1), (1 / ((t 0 i j : ℝ) + 1))) *
    ∏ e : Fin N, ∏ i : O.J, fcD (depSet t g e.1) (arrS t g e i)

end defsD

theorem pend_mem_depSet {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) {e : Fin N} {p : ℕ} (h : pendS t g e p) :
    p ∈ depSet t g e.1 := by
  obtain ⟨e₀, he, i, _, hp, _⟩ := h
  unfold depSet
  refine Finset.mem_biUnion.mpr ⟨e₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, ?_⟩
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hp⟩

/-- **`π_H ≤ nasW`** quando os nascimentos são primos distintos. -/
theorem pi_le_nasW {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (hinj : Set.InjOn (prB t g) (bornS t g)) :
    ∏ p ∈ psH t g, (1 / ((p : ℝ) + 1)) ≤ nasW t g := by
  classical
  rw [prod_psH hinj]
  unfold bornS nasW
  rw [Finset.prod_disjSum]
  apply mul_le_mul
  · rw [← Finset.univ_product_univ, Finset.prod_product]
    rfl
  · rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    refine Finset.prod_le_prod₀ (fun e _ => Finset.prod_nonneg (fun i _ => ?_))
      (fun e _ => Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_))
    · split_ifs <;> positivity
    · split_ifs <;> positivity
    · simp only [prB, Sum.elim_inr]
      by_cases h : pendS t g e (arrS t g e i)
      · rw [if_neg (not_not.mpr h)]
        unfold fcD
        rw [if_pos (pend_mem_depSet t g h)]
      · rw [if_pos h]
        exact fcD_ge _ _
  · exact Finset.prod_nonneg (fun _ _ => by first | positivity | (split_ifs <;> positivity))
  · exact Finset.prod_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => by positivity))

/-- Nos passeios relativos de `HH` com `C_H ≠ 0` os nascimentos são primos distintos. -/
theorem born_inj_HH (HS : O.HipSup) {Dd : ℝ} {N : ℕ} {H : O.RelW N} (hH : H ∈ O.HH Dd N)
    (hC : O.CH Dd H.2.1 H.2.2 H.1 ≠ 0) :
    Set.InjOn (prB H.2.1 H.2.2) (bornS H.2.1 H.2.2) := by
  classical
  unfold HH at hH
  obtain ⟨⟨v₀, f, g⟩, _, rfl⟩ := Finset.mem_image.mp hH
  have hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2 := by
    by_contra hn
    apply hC
    unfold CH
    rw [if_neg]
    exact hn
  exact born_inj HS f g hc

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.pi_le_nasW
#print axioms H1Lichtman.DadosOp.born_inj_HH
