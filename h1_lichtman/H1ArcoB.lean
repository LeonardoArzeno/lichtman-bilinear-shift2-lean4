/-
# Os arcos maiores: pesos × núcleo e as células do lado u   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1 em lean" e "sim, baixe os dois e continue". Sub-etapa 1.2
  (Proposição 8.2 de Lichtman a partir da 8.1). Este arquivo reescreve a integranda Iθ dos arcos
  maiores como Σ W_u·W_v·Φ_ω((u − u')/Y) com u = a_g·mn, u' = a_f·rs, e dá as células multiplicativas
  do lado u.

DEFINIÇÕES
  Gs         = {g ∈ Afam : Y ≤ a_g ≤ 4Y}.
  uval g P   = a_g·(P.1·P.2).
  fiu θ β    = θ·a_g(mn + 2) − β·a_g·mn.
  Wu, Wv     = peso·e(±fiu).
  cel ε v    = ⌊log v / log(1 + ε)⌋₊   (célula de v ≥ 1).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `Iθ_pesos` : η = 0 fora de [1, 4], Y > 0 ⟹ Iθ θ = Σ_{g∈Gs,P} Σ_{f∈Gs,P'} Wu·Wv·Φ_{βY}((u − u')/Y).
  * `cel_spec` : v ≥ 1, ε > 0 ⟹ (1 + ε)^{cel ε v} ≤ v < (1 + ε)^{cel ε v + 1}.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H1ArcoA
import Mathlib.Tactic

open Finset MeasureTheory

namespace H1Lichtman

open CotaDoVazamento

namespace Dados

variable (D : Dados)

/-- `G_s = {g ∈ Afam : Y ≤ a_g ≤ 4Y}`. -/
noncomputable def Gs : Finset (D.J → ℕ) :=
  (Afam D.α D.x D.J).filter (fun g => D.Y ≤ aProd g ∧ (aProd g : ℝ) ≤ 4 * D.Y)

/-- `u = a_g·mn`. -/
def uval (g : D.J → ℕ) (P : ℕ × ℕ) : ℕ := aProd g * (P.1 * P.2)

/-- A fase do lado u. -/
noncomputable def fiu (θ β : ℝ) (g : D.J → ℕ) (P : ℕ × ℕ) : ℝ :=
  θ * ((aProd g : ℝ) * (((P.1 * P.2 : ℕ) : ℝ) + 2)) - β * (D.uval g P : ℝ)

/-- Peso do lado u. -/
noncomputable def Wu (θ β : ℝ) (g : D.J → ℕ) (P : ℕ × ℕ) : ℂ :=
  (D.peso g P : ℂ) * ee (D.fiu θ β g P)

/-- Peso do lado u'. -/
noncomputable def Wv (θ β : ℝ) (f : D.J → ℕ) (P' : ℕ × ℕ) : ℂ :=
  (D.peso f P' : ℂ) * ee (-(D.fiu θ β f P'))

end Dados

theorem peso_zero_fora (D : Dados) (hY : 0 < D.Y) (hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4)
    {g : D.J → ℕ} (hg : g ∉ D.Gs) (hgA : g ∈ Afam D.α D.x D.J) (P : ℕ × ℕ) : D.peso g P = 0 := by
  unfold Dados.peso
  have : D.η ((aProd g : ℝ) / D.Y) = 0 := by
    by_contra hne
    obtain ⟨h1, h2⟩ := hηs _ hne
    apply hg
    unfold Dados.Gs
    rw [mem_filter]
    refine ⟨hgA, ?_, ?_⟩
    · rwa [le_div_iff₀ hY, one_mul] at h1
    · rwa [div_le_iff₀ hY] at h2
  rw [this]; ring

theorem Gs_sub (D : Dados) : D.Gs ⊆ Afam D.α D.x D.J := filter_subset _ _

/-- O termo de Iθ na forma pesos × núcleo. -/
theorem termo_pesos (D : Dados) (hY : 0 < D.Y) (θ β : ℝ) (f g : D.J → ℕ) (P P' : ℕ × ℕ) :
    D.pp f g P P' * ((psi1 ((D.tdet f g P P' : ℝ) / D.Y) : ℂ) *
        ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)))
      = D.Wu θ β g P * D.Wv θ β f P' *
          Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y) := by
  have ht : (D.tdet f g P P' : ℝ) = (D.uval g P : ℝ) - (D.uval f P' : ℝ) := by
    unfold Dados.tdet Dados.uval; push_cast; ring
  have hfase : (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ)
      = (aProd g : ℝ) * (((P.1 * P.2 : ℕ) : ℝ) + 2) - (aProd f : ℝ) * (((P'.1 * P'.2 : ℕ) : ℝ) + 2) := by
    unfold fase Dados.tdet; push_cast; ring
  unfold Dados.pp Dados.Wu Dados.Wv Phi
  rw [← ht]
  have hYne : D.Y ≠ 0 := hY.ne'
  have hee : ee (θ * (fase (D.tdet f g P P') (aProd f) (aProd g) : ℝ))
      = ee (D.fiu θ β g P) * ee (-(D.fiu θ β f P')) * ee (β * D.Y * ((D.tdet f g P P' : ℝ) / D.Y)) := by
    rw [← ee_add, ← ee_add]
    congr 1
    unfold Dados.fiu Dados.uval
    rw [hfase, ht]
    unfold Dados.uval
    field_simp
    push_cast
    ring
  rw [hee]
  have hp : (D.peso f P : ℂ) * (D.peso g P' : ℂ) = (D.peso g P : ℂ) * (D.peso f P' : ℂ) := by
    unfold Dados.peso; push_cast; ring
  push_cast
  rw [hp]
  ring

/-- **Iθ na forma pesos × núcleo**, restrita a `Gs`. -/
theorem Iθ_pesos (D : Dados) (hY : 0 < D.Y) (hηs : ∀ t, D.η t ≠ 0 → 1 ≤ t ∧ t ≤ 4) (θ β : ℝ) :
    D.Iθ θ = ∑ g ∈ D.Gs, ∑ P ∈ D.caixa, ∑ f ∈ D.Gs, ∑ P' ∈ D.caixa,
      D.Wu θ β g P * D.Wv θ β f P' *
        Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y) := by
  unfold Dados.Iθ
  simp_rw [termo_pesos D hY θ β]
  -- restringe f e g a Gs
  have hWu0 : ∀ g ∈ Afam D.α D.x D.J, g ∉ D.Gs → ∀ P, D.Wu θ β g P = 0 := by
    intro g hgA hg P
    unfold Dados.Wu; rw [peso_zero_fora D hY hηs hg hgA P]; simp
  have hWv0 : ∀ f ∈ Afam D.α D.x D.J, f ∉ D.Gs → ∀ P', D.Wv θ β f P' = 0 := by
    intro f hfA hf P'
    unfold Dados.Wv; rw [peso_zero_fora D hY hηs hf hfA P']; simp
  have e1 : ∀ f ∈ Afam D.α D.x D.J, ∑ g ∈ Afam D.α D.x D.J, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        D.Wu θ β g P * D.Wv θ β f P' * Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y)
      = ∑ g ∈ D.Gs, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        D.Wu θ β g P * D.Wv θ β f P' * Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y) := by
    intro f _
    symm
    apply sum_subset (Gs_sub D)
    intro g hgA hg
    refine sum_eq_zero fun P _ => sum_eq_zero fun P' _ => ?_
    rw [hWu0 g hgA hg P]; ring
  rw [sum_congr rfl e1]
  have e2 : ∑ f ∈ Afam D.α D.x D.J, ∑ g ∈ D.Gs, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        D.Wu θ β g P * D.Wv θ β f P' * Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y)
      = ∑ f ∈ D.Gs, ∑ g ∈ D.Gs, ∑ P ∈ D.caixa, ∑ P' ∈ D.caixa,
        D.Wu θ β g P * D.Wv θ β f P' * Phi (β * D.Y) (((D.uval g P : ℝ) - (D.uval f P' : ℝ)) / D.Y) := by
    symm
    apply sum_subset (Gs_sub D)
    intro f hfA hf
    refine sum_eq_zero fun g _ => sum_eq_zero fun P _ => sum_eq_zero fun P' _ => ?_
    rw [hWv0 f hfA hf P']; ring
  rw [e2, sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]

/-! ## As células -/

/-- A célula de `v ≥ 1` na escala `1 + ε`. -/
noncomputable def cel (ε v : ℝ) : ℕ := ⌊Real.log v / Real.log (1 + ε)⌋₊

theorem cel_spec {ε v : ℝ} (hε : 0 < ε) (hv : 1 ≤ v) :
    (1 + ε) ^ (cel ε v) ≤ v ∧ v < (1 + ε) ^ (cel ε v + 1) := by
  have hl : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  have hv0 : 0 < v := by linarith
  have hlv : 0 ≤ Real.log v / Real.log (1 + ε) := div_nonneg (Real.log_nonneg hv) hl.le
  have h1 := Nat.floor_le hlv
  have h2 := Nat.lt_floor_add_one (Real.log v / Real.log (1 + ε))
  unfold cel
  set c := ⌊Real.log v / Real.log (1 + ε)⌋₊
  constructor
  · rw [← Real.exp_log hv0, ← Real.exp_log (by positivity : (0 : ℝ) < (1 + ε) ^ c), Real.log_pow]
    apply Real.exp_le_exp.mpr
    rw [le_div_iff₀ hl] at h1
    linarith
  · rw [← Real.exp_log hv0, ← Real.exp_log (by positivity : (0 : ℝ) < (1 + ε) ^ (c + 1)),
      Real.log_pow]
    apply Real.exp_lt_exp.mpr
    rw [div_lt_iff₀ hl] at h2
    push_cast
    linarith

end H1Lichtman

#print axioms H1Lichtman.Iθ_pesos
#print axioms H1Lichtman.cel_spec
