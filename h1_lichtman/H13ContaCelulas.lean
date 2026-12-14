/-
# Contagens de pontos primitivos, a Cor. 10.1 semiaberta e as células em r   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Terceira peça do item (d) da etapa 1.3 (média nas
  bases, Lichtman Prop. 10.2): a contabilidade das contagens de pontos primitivos da base por
  predicado, a forma da Cor. 10.1 que entra em cada célula de r e a partição em K células.

DEFINIÇÕES
  basePts A B₀ = pontos primitivos (x, y) ∈ [1, 16A] × [1, 16B₀]  (a base da Cor. 10.1).
  cnt A B₀ Q   = #{v ∈ basePts : Q v}.
  divP ps u v  : p | x·u_p,1 + x₀·u_p,2 para todo p ∈ ps.
  caixaF, caixaH : x/A ∈ [a₁, b₁], y/B₀ ∈ [a₂, b₂], r_v ∈ [a₃, b₃] (fechada) ou [a₃, b₃) (semiaberta).
  mainC, errC  : o termo principal e o erro da Cor. 10.1.
  discr … π Q  = #(Q ∧ divP) − π·#Q  (a discrepância de Q).
  celula K v   = ⌊K·r_v⌋.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `contaCor_eq_cnt` : contaCor = cnt (caixa fechada ∧ divP).
  * `cnt_mono`, `cnt_or`, `cnt_split`, `cnt_false`, `cnt_congr` : regras das contagens.
  * `cnt_F_abs` : a Cor. 10.1 (hipótese Cor101 C θ) na linguagem de cnt.
  * `cnt_H_abs` : a versão semiaberta em r, com erro 2·errC (os pontos com r_v = b₃ têm termo
    principal zero).
  * `cnt_F_le` : cota superior para caixas possivelmente vazias, com (b − a)⁺.
  * `soma_eq_discr` : Σ_{v ∈ base} [Q v]·([divP v] − π) = discr Q.
  * `discr_split`, `abs_discr_le`, `discr_vazio`, `discr_congr` : regras das discrepâncias.
  * `celula_lt`, `celula_iff` : celula K v = k ⟺ k/K ≤ r_v < (k+1)/K.
  * `discr_celulas` : discr Q = Σ_{k < K} discr (Q ∧ celula = k).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` (Lichtman Cor. 10.1; em H13Cor101 ela vem do Lema A.1 de Lü–Wang–Wu).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1 e a prova da Prop. 10.2.
-/
import H13Criticos
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Contagens de pontos primitivos por predicado -/

/-- A base de pontos primitivos da Cor. 10.1. -/
noncomputable def basePts (A B₀ : ℝ) : Finset (ℕ × ℕ) :=
  (Finset.Icc 1 ⌊16 * A⌋₊ ×ˢ Finset.Icc 1 ⌊16 * B₀⌋₊).filter (fun v => Nat.Coprime v.1 v.2)

open Classical in
/-- O número de pontos primitivos da base que satisfazem `Q`. -/
noncomputable def cnt (A B₀ : ℝ) (Q : ℕ × ℕ → Prop) : ℕ := ((basePts A B₀).filter Q).card

/-- A divisibilidade da Cor. 10.1. -/
def divP (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (v : ℕ × ℕ) : Prop :=
  ∀ p ∈ ps, (p : ℤ) ∣ (v.1 : ℤ) * (u p).1 + (x0V v : ℤ) * (u p).2

/-- A caixa fechada. -/
def caixaF (A B₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (v : ℕ × ℕ) : Prop :=
  a₁ ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ b₁ ∧ a₂ ≤ (v.2 : ℝ) / B₀ ∧ (v.2 : ℝ) / B₀ ≤ b₂ ∧
    a₃ ≤ rV v ∧ rV v ≤ b₃

/-- A caixa semiaberta em `r`. -/
def caixaH (A B₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) (v : ℕ × ℕ) : Prop :=
  a₁ ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ b₁ ∧ a₂ ≤ (v.2 : ℝ) / B₀ ∧ (v.2 : ℝ) / B₀ ≤ b₂ ∧
    a₃ ≤ rV v ∧ rV v < b₃

/-- O termo principal da Cor. 10.1. -/
noncomputable def mainC (A B₀ : ℝ) (ps : Finset ℕ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℝ :=
  A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) * ∏ p ∈ ps, (1 / ((p : ℝ) + 1))

/-- O erro da Cor. 10.1. -/
noncomputable def errC (C θ A B₀ : ℝ) (ps : Finset ℕ) : ℝ :=
  C * A * B₀ * (∏ p ∈ ps, (p : ℝ)) ^ 5 * (min A B₀) ^ (-θ)

theorem contaCor_eq_cnt (A B₀ : ℝ) (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) :
    contaCor A B₀ ps u a₁ b₁ a₂ b₂ a₃ b₃ =
      cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) := by
  classical
  unfold contaCor cnt basePts
  congr 1
  ext v
  simp only [Finset.mem_filter]
  unfold caixaF divP
  tauto

/-- Igualdade de cardinais de filtros com predicados equivalentes (quaisquer instâncias). -/
theorem card_filter_iff {α : Type*} {s : Finset α} {p q : α → Prop} [DecidablePred p]
    [DecidablePred q] (h : ∀ x, p x ↔ q x) : (s.filter p).card = (s.filter q).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, h]

/-- Igualdade de cardinais de filtros, com as instâncias determinadas pelo alvo. -/
theorem card_filter_iff' {α : Type*} {s : Finset α} {p q : α → Prop} {ip : DecidablePred p}
    {iq : DecidablePred q} (h : ∀ x, p x ↔ q x) :
    (@Finset.filter α p ip s).card = (@Finset.filter α q iq s).card := by
  congr 1
  ext x
  simp only [Finset.mem_filter, h]

theorem cnt_congr {A B₀ : ℝ} {Q Q' : ℕ × ℕ → Prop} (h : ∀ v, Q v ↔ Q' v) :
    cnt A B₀ Q = cnt A B₀ Q' := by
  classical
  unfold cnt
  exact card_filter_iff h

theorem cnt_mono {A B₀ : ℝ} {Q Q' : ℕ × ℕ → Prop} (h : ∀ v, Q v → Q' v) :
    cnt A B₀ Q ≤ cnt A B₀ Q' := by
  classical
  unfold cnt
  exact Finset.card_le_card (Finset.monotone_filter_right _ (fun v _ hv => h v hv))

theorem cnt_or (A B₀ : ℝ) (Q Q' : ℕ × ℕ → Prop) :
    cnt A B₀ (fun v => Q v ∨ Q' v) ≤ cnt A B₀ Q + cnt A B₀ Q' := by
  classical
  unfold cnt
  calc _ ≤ ((basePts A B₀).filter Q ∪ (basePts A B₀).filter Q').card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_union] at hv ⊢
        tauto
    _ ≤ _ := Finset.card_union_le _ _

theorem cnt_split (A B₀ : ℝ) (Q P : ℕ × ℕ → Prop) :
    cnt A B₀ Q = cnt A B₀ (fun v => Q v ∧ P v) + cnt A B₀ (fun v => Q v ∧ ¬ P v) := by
  classical
  unfold cnt
  have hu : (basePts A B₀).filter Q = (basePts A B₀).filter (fun v => Q v ∧ P v) ∪
      (basePts A B₀).filter (fun v => Q v ∧ ¬ P v) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_union]
    tauto
  have hd : Disjoint ((basePts A B₀).filter (fun v => Q v ∧ P v))
      ((basePts A B₀).filter (fun v => Q v ∧ ¬ P v)) := by
    rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact h2.2.2 h1.2.2
  rw [hu, Finset.card_union_of_disjoint hd]
  congr 1 <;> exact card_filter_iff' (fun _ => Iff.rfl)

theorem cnt_false (A B₀ : ℝ) {Q : ℕ × ℕ → Prop} (h : ∀ v ∈ basePts A B₀, ¬ Q v) :
    cnt A B₀ Q = 0 := by
  classical
  unfold cnt
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  exact h v hv

/-! ## 2. As cotas da Cor. 10.1 que usamos -/

section Cor

variable {C θ : ℝ} (hC : Cor101 C θ) {A B₀ : ℝ} (hA : 2 ≤ A) (hB : 2 ≤ B₀)
  {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) {u : ℕ → ℤ × ℤ}
  (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2))

include hC hA hB hps hu in
theorem cnt_F_abs {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : 1 ≤ a₁) (h2 : a₁ ≤ b₁) (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂)
    (h5 : a₂ ≤ b₂) (h6 : b₂ ≤ 16) (h7 : 0 ≤ a₃) (h8 : a₃ ≤ b₃) (h9 : b₃ ≤ 1) :
    |(cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) : ℝ) -
        mainC A B₀ ps a₁ b₁ a₂ b₂ a₃ b₃| ≤ errC C θ A B₀ ps := by
  rw [← contaCor_eq_cnt]
  exact hC A B₀ hA hB ps hps u hu a₁ b₁ a₂ b₂ a₃ b₃ h1 h2 h3 h4 h5 h6 h7 h8 h9

include hC hA hB hps hu in
/-- **A Cor. 10.1 semiaberta em `r`**: o erro dobra. -/
theorem cnt_H_abs {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : 1 ≤ a₁) (h2 : a₁ ≤ b₁) (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂)
    (h5 : a₂ ≤ b₂) (h6 : b₂ ≤ 16) (h7 : 0 ≤ a₃) (h8 : a₃ ≤ b₃) (h9 : b₃ ≤ 1) :
    |(cnt A B₀ (fun v => caixaH A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) : ℝ) -
        mainC A B₀ ps a₁ b₁ a₂ b₂ a₃ b₃| ≤ 2 * errC C θ A B₀ ps := by
  have hF := cnt_F_abs hC hA hB hps hu h1 h2 h3 h4 h5 h6 h7 h8 h9
  have hF' := cnt_F_abs hC hA hB hps hu h1 h2 h3 h4 h5 h6 (le_trans h7 h8) le_rfl h9
  have hm0 : mainC A B₀ ps a₁ b₁ a₂ b₂ b₃ b₃ = 0 := by unfold mainC; ring
  rw [hm0, sub_zero] at hF'
  have hle : cnt A B₀ (fun v => caixaH A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) ≤
      cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) := by
    apply cnt_mono
    rintro v ⟨⟨c1, c2, c3, c4, c5, c6⟩, hd⟩
    exact ⟨⟨c1, c2, c3, c4, c5, c6.le⟩, hd⟩
  have hge : cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) ≤
      cnt A B₀ (fun v => caixaH A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) +
      cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ b₃ b₃ v ∧ divP ps u v) := by
    refine le_trans (cnt_mono ?_) (cnt_or A B₀ _ _)
    rintro v ⟨⟨c1, c2, c3, c4, c5, c6⟩, hd⟩
    rcases lt_or_eq_of_le c6 with h | h
    · exact Or.inl ⟨⟨c1, c2, c3, c4, c5, h⟩, hd⟩
    · exact Or.inr ⟨⟨c1, c2, c3, c4, h.ge, c6⟩, hd⟩
  have hle' : (cnt A B₀ (fun v => caixaH A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) : ℝ) ≤
      cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) := by exact_mod_cast hle
  have hge' : (cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) : ℝ) ≤
      cnt A B₀ (fun v => caixaH A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) +
      cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ b₃ b₃ v ∧ divP ps u v) := by exact_mod_cast hge
  rw [abs_le] at hF hF' ⊢
  constructor <;> linarith [hF.1, hF.2, hF'.1, hF'.2]

include hC hA hB hps hu in
/-- **A cota superior da Cor. 10.1 para caixas possivelmente vazias**. -/
theorem cnt_F_le {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : 1 ≤ a₁) (h3 : b₁ ≤ 16) (h4 : 1 ≤ a₂)
    (h6 : b₂ ≤ 16) (h7 : 0 ≤ a₃) (h9 : b₃ ≤ 1) (hE : 0 ≤ errC C θ A B₀ ps) :
    (cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) : ℝ) ≤
      A * B₀ * max (b₁ - a₁) 0 * max (b₂ - a₂) 0 * max (b₃ - a₃) 0 * (6 / Real.pi ^ 2) *
        ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) + errC C θ A B₀ ps := by
  have hA0 : (0 : ℝ) ≤ A := by linarith
  have hB0 : (0 : ℝ) ≤ B₀ := by linarith
  have hpi : (0 : ℝ) ≤ 6 / Real.pi ^ 2 := by positivity
  have hP : (0 : ℝ) ≤ ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) :=
    Finset.prod_nonneg (fun p _ => by positivity)
  by_cases hab : a₁ ≤ b₁ ∧ a₂ ≤ b₂ ∧ a₃ ≤ b₃
  · obtain ⟨h2, h5, h8⟩ := hab
    have := cnt_F_abs hC hA hB hps hu h1 h2 h3 h4 h5 h6 h7 h8 h9
    rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
    have := (abs_le.mp this).2
    unfold mainC at this
    linarith
  · have h0 : cnt A B₀ (fun v => caixaF A B₀ a₁ b₁ a₂ b₂ a₃ b₃ v ∧ divP ps u v) = 0 := by
      apply cnt_false
      rintro v _ ⟨⟨c1, c2, c3, c4, c5, c6⟩, _⟩
      exact hab ⟨le_trans c1 c2, le_trans c3 c4, le_trans c5 c6⟩
    rw [h0, Nat.cast_zero]
    have : 0 ≤ A * B₀ * max (b₁ - a₁) 0 * max (b₂ - a₂) 0 * max (b₃ - a₃) 0 * (6 / Real.pi ^ 2) *
        ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) := by
      have := le_max_right (b₁ - a₁) 0
      have := le_max_right (b₂ - a₂) 0
      have := le_max_right (b₃ - a₃) 0
      positivity
    linarith

end Cor

/-! ## 3. A discrepância de um predicado e a partição em células -/

/-- A discrepância `#(Q ∧ div) − π·#Q`. -/
noncomputable def discr (A B₀ : ℝ) (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (π : ℝ) (Q : ℕ × ℕ → Prop) : ℝ :=
  (cnt A B₀ (fun v => Q v ∧ divP ps u v) : ℝ) - π * (cnt A B₀ Q : ℝ)

open Classical in
theorem soma_eq_discr (A B₀ : ℝ) (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (π : ℝ) (Q : ℕ × ℕ → Prop) :
    ∑ v ∈ basePts A B₀, (if Q v then ((if divP ps u v then (1 : ℝ) else 0) - π) else 0) =
      discr A B₀ ps u π Q := by
  unfold discr cnt
  rw [Finset.natCast_card_filter, Finset.natCast_card_filter, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  by_cases hq : Q v <;> by_cases hd : divP ps u v <;> simp [hq, hd]

theorem discr_split (A B₀ : ℝ) (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (π : ℝ) (Q P : ℕ × ℕ → Prop) :
    discr A B₀ ps u π Q = discr A B₀ ps u π (fun v => Q v ∧ P v) +
      discr A B₀ ps u π (fun v => Q v ∧ ¬ P v) := by
  unfold discr
  have e1 := cnt_split A B₀ (fun v => Q v ∧ divP ps u v) P
  have e2 := cnt_split A B₀ Q P
  have e1' : cnt A B₀ (fun v => Q v ∧ divP ps u v) =
      cnt A B₀ (fun v => (Q v ∧ P v) ∧ divP ps u v) + cnt A B₀ (fun v => (Q v ∧ ¬ P v) ∧ divP ps u v) := by
    rw [e1]
    congr 1
    · exact cnt_congr (fun v => by tauto)
    · exact cnt_congr (fun v => by tauto)
  rw [e1', e2]
  push_cast
  ring

theorem discr_congr {A B₀ : ℝ} {ps : Finset ℕ} {u : ℕ → ℤ × ℤ} {π : ℝ} {Q Q' : ℕ × ℕ → Prop}
    (h : ∀ v, Q v ↔ Q' v) : discr A B₀ ps u π Q = discr A B₀ ps u π Q' := by
  have : Q = Q' := funext (fun v => propext (h v))
  rw [this]

theorem abs_discr_le (A B₀ : ℝ) (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) {π : ℝ} (hπ : 0 ≤ π)
    (Q : ℕ × ℕ → Prop) :
    |discr A B₀ ps u π Q| ≤ (cnt A B₀ (fun v => Q v ∧ divP ps u v) : ℝ) + π * (cnt A B₀ Q : ℝ) := by
  unfold discr
  have h1 : (0 : ℝ) ≤ cnt A B₀ (fun v => Q v ∧ divP ps u v) := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ π * cnt A B₀ Q := mul_nonneg hπ (Nat.cast_nonneg _)
  rw [abs_le]; constructor <;> linarith

theorem discr_vazio {A B₀ : ℝ} {ps : Finset ℕ} {u : ℕ → ℤ × ℤ} {π : ℝ} {Q : ℕ × ℕ → Prop}
    (h : ∀ v ∈ basePts A B₀, ¬ Q v) : discr A B₀ ps u π Q = 0 := by
  unfold discr
  rw [cnt_false A B₀ h, cnt_false A B₀ (fun v hv hq => h v hv hq.1)]
  simp

/-- A célula de `v`: `⌊K·r_v⌋`. -/
noncomputable def celula (K : ℕ) (v : ℕ × ℕ) : ℕ := ⌊(K : ℝ) * rV v⌋₊

theorem rV_lt_one {v : ℕ × ℕ} (hx : 1 ≤ v.1) : rV v < 1 := by
  rw [rV_eq]
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast hx
  rw [div_lt_one hx0]
  exact_mod_cast x0V_lt hx

theorem mem_basePts {A B₀ : ℝ} {v : ℕ × ℕ} (hv : v ∈ basePts A B₀) :
    1 ≤ v.1 ∧ 1 ≤ v.2 ∧ Nat.Coprime v.1 v.2 := by
  unfold basePts at hv
  obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hv
  obtain ⟨ha, hb⟩ := Finset.mem_product.mp h1
  exact ⟨(Finset.mem_Icc.mp ha).1, (Finset.mem_Icc.mp hb).1, h2⟩

theorem celula_lt {K : ℕ} (hK : 0 < K) {v : ℕ × ℕ} (hx : 1 ≤ v.1) : celula K v < K := by
  unfold celula
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hr := rV_lt_one hx
  have hr0 := rV_nonneg v
  rw [Nat.floor_lt (by positivity)]
  nlinarith

theorem celula_iff {K : ℕ} (hK : 0 < K) (v : ℕ × ℕ) (k : ℕ) :
    celula K v = k ↔ (k : ℝ) / K ≤ rV v ∧ rV v < ((k : ℝ) + 1) / K := by
  unfold celula
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  rw [Nat.floor_eq_iff (by have := rV_nonneg v; positivity)]
  rw [div_le_iff₀ hK0, lt_div_iff₀ hK0]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **A partição em células**: a discrepância é a soma das discrepâncias nas `K` células. -/
theorem discr_celulas {A B₀ : ℝ} (ps : Finset ℕ) (u : ℕ → ℤ × ℤ) (π : ℝ) (Q : ℕ × ℕ → Prop)
    {K : ℕ} (hK : 0 < K) :
    discr A B₀ ps u π Q = ∑ k ∈ Finset.range K, discr A B₀ ps u π (fun v => Q v ∧ celula K v = k) := by
  classical
  have hmaps : ∀ (R : ℕ × ℕ → Prop), ∀ v ∈ (basePts A B₀).filter R, celula K v ∈ Finset.range K := by
    intro R v hv
    exact Finset.mem_range.mpr (celula_lt hK (mem_basePts (Finset.mem_filter.mp hv).1).1)
  have hc : ∀ (R : ℕ × ℕ → Prop), (cnt A B₀ R : ℝ) =
      ∑ k ∈ Finset.range K, (cnt A B₀ (fun v => R v ∧ celula K v = k) : ℝ) := by
    intro R
    unfold cnt
    rw [Finset.card_eq_sum_card_fiberwise (hmaps R)]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.filter_filter]
    exact_mod_cast card_filter_iff' (fun _ => Iff.rfl)
  unfold discr
  rw [hc (fun v => Q v ∧ divP ps u v), hc Q, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [cnt_congr (Q := fun v => (Q v ∧ divP ps u v) ∧ celula K v = k)
    (Q' := fun v => (Q v ∧ celula K v = k) ∧ divP ps u v) (fun v => by tauto)]

end H1Lichtman

#print axioms H1Lichtman.cnt_H_abs
#print axioms H1Lichtman.cnt_F_le
#print axioms H1Lichtman.soma_eq_discr
#print axioms H1Lichtman.discr_celulas
#print axioms H1Lichtman.discr_split
