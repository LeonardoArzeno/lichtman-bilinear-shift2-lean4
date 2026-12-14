/-
# Tuplas ordenadas de primos distintos e a massa dos primos auxiliares   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean" e "continue a etapa 1.3". Este arquivo: a contagem
  das tuplas ordenadas de primos auxiliares da seção 9.2 de Lichtman (arXiv 2611.28392), que dá
  a massa auxiliar de (9.14). Uso tuplas ordenadas no lugar do produto d: o fator (J!)^k de
  Lichtman (9.11) some e a massa total é exatamente um produto de somas.

DEFINIÇÕES
  tupInj S n     : as tuplas injetivas t : Fin n → α com valores em S.
  massa S w n    = Σ_{t ∈ tupInj S n} ∏_l w(t l).

O QUE ESTÁ PROVADO
  * `insertNth_injective_iff` : insertNth p x f é injetiva ⟺ x fora da imagem de f e f injetiva.
  * `massa_zero`, `massa_succ` : massa S w 0 = 1;
        massa S w (n+1) = Σ_{t ∈ tupInj S n} (∏_l w(t l))·Σ_{p ∈ S fora de t} w(p).
  * `massa_nonneg`, `massa_le` : se w ≥ 0 em S, então 0 ≤ massa S w n ≤ (Σ_S w)^n.
  * `um_menos_massa_le` : se 0 ≤ w ≤ m em S, 0 ≤ m e Σ_S w ≤ 1, então
        1 − massa S w n ≤ n·(1 − Σ_S w) + n²·m.
  * `um_menos_prod_le` : se 0 ≤ a_i ≤ 1, então 1 − ∏ a_i ≤ Σ (1 − a_i).
  * `soma_pi_massa` : a soma sobre famílias de tuplas (uma por intervalo) de ∏_i ∏_l w_i é
        ∏_i massa.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * são as normalizações de Lichtman (9.14): w_i(p) = 1/(p·V_i), com Σ_{p ∈ 𝒫_i} w_i(p) = 1.
-/
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

open Finset

namespace H1Lichtman

variable {α : Type*} [DecidableEq α]

/-- As tuplas injetivas de comprimento `n` com valores em `S`. -/
def tupInj (S : Finset α) (n : ℕ) : Finset (Fin n → α) :=
  (Fintype.piFinset (fun _ : Fin n => S)).filter Function.Injective

theorem mem_tupInj {S : Finset α} {n : ℕ} {t : Fin n → α} :
    t ∈ tupInj S n ↔ (∀ l, t l ∈ S) ∧ Function.Injective t := by
  unfold tupInj; rw [mem_filter, Fintype.mem_piFinset]

/-- `insertNth p x f` é injetiva sse `x` está fora da imagem de `f` e `f` é injetiva. -/
theorem insertNth_injective_iff {n : ℕ} (p : Fin (n + 1)) (x : α) (f : Fin n → α) :
    Function.Injective (Fin.insertNth p x f) ↔ (∀ j, f j ≠ x) ∧ Function.Injective f := by
  set g : Fin (n + 1) → α := Fin.insertNth p x f with hg
  have g_same : g p = x := by rw [hg]; exact Fin.insertNth_apply_same (α := fun _ => α) p x f
  have g_succ : ∀ j, g (p.succAbove j) = f j := fun j => by
    rw [hg]; exact Fin.insertNth_apply_succAbove (α := fun _ => α) p x f j
  constructor
  · intro h
    refine ⟨fun j hj => ?_, fun i j hij => ?_⟩
    · have e : g (p.succAbove j) = g p := by rw [g_succ, g_same]; exact hj
      exact Fin.succAbove_ne p j (h e)
    · have e : g (p.succAbove i) = g (p.succAbove j) := by rw [g_succ, g_succ]; exact hij
      exact Fin.succAbove_right_injective (h e)
  · rintro ⟨hx, hf⟩ i j hij
    rcases Fin.eq_self_or_eq_succAbove p i with hi | ⟨i', hi⟩ <;>
      rcases Fin.eq_self_or_eq_succAbove p j with hj | ⟨j', hj⟩
    · rw [hi, hj]
    · rw [hi, hj, g_same, g_succ] at hij
      exact absurd hij.symm (hx j')
    · rw [hi, hj, g_same, g_succ] at hij
      exact absurd hij (hx i')
    · rw [hi, hj, g_succ, g_succ] at hij
      rw [hi, hj, hf hij]

/-- A massa das tuplas injetivas: `Σ_{t ∈ tupInj S n} ∏_l w(t l)`. -/
def massa (S : Finset α) (w : α → ℝ) (n : ℕ) : ℝ := ∑ t ∈ tupInj S n, ∏ l, w (t l)

theorem massa_zero (S : Finset α) (w : α → ℝ) : massa S w 0 = 1 := by
  unfold massa tupInj
  have hf : ∀ t : Fin 0 → α, Function.Injective t := fun t => Function.injective_of_subsingleton t
  rw [Finset.filter_true_of_mem (fun t _ => hf t)]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [Fintype.card_piFinset]
  simp

/-- A recursão da massa, separando a primeira coordenada. -/
theorem massa_succ (S : Finset α) (w : α → ℝ) (n : ℕ) :
    massa S w (n + 1) =
      ∑ t ∈ tupInj S n, (∏ l, w (t l)) * ∑ p ∈ S.filter (fun p => ∀ l, t l ≠ p), w p := by
  unfold massa tupInj
  rw [Finset.sum_filter, Finset.sum_filter]
  have e : ∑ t ∈ Fintype.piFinset (fun _ : Fin (n + 1) => S),
        (if Function.Injective t then ∏ l, w (t l) else 0)
      = ∑ q ∈ S ×ˢ Fintype.piFinset (fun _ : Fin n => S),
          (if Function.Injective (Fin.cons q.1 q.2 : Fin (n + 1) → α) then
            ∏ l, w ((Fin.cons q.1 q.2 : Fin (n + 1) → α) l) else 0) := by
    refine Finset.sum_nbij' (fun t => (t 0, Fin.tail t)) (fun q => Fin.cons q.1 q.2)
      ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rw [Fintype.mem_piFinset] at ht
      rw [Finset.mem_product, Fintype.mem_piFinset]
      exact ⟨ht 0, fun i => ht _⟩
    · intro q hq
      rw [Finset.mem_product, Fintype.mem_piFinset] at hq
      rw [Fintype.mem_piFinset]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hq.1
      · simpa using hq.2 j
    · intro t _; exact Fin.cons_self_tail t
    · intro q _; simp
    · intro t _; simp only [Fin.cons_self_tail]
  rw [e, Finset.sum_product, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  dsimp only
  by_cases hinj : Function.Injective x
  · rw [if_pos hinj, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hr : ∀ l, x l ≠ p
    · have hr' : p ∉ Set.range x := by
        rintro ⟨l, hl⟩; exact hr l hl
      have hc : Function.Injective (Fin.cons p x : Fin (n + 1) → α) :=
        Fin.cons_injective_iff.mpr ⟨hr', hinj⟩
      rw [if_pos hc, if_pos hr, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    · have hc : ¬ Function.Injective (Fin.cons p x : Fin (n + 1) → α) := by
        intro h
        apply hr
        intro l hl
        exact (Fin.cons_injective_iff.mp h).1 ⟨l, hl⟩
      rw [if_neg hc, if_neg hr]
  · rw [if_neg hinj]
    refine Finset.sum_eq_zero fun p _ => ?_
    have hc : ¬ Function.Injective (Fin.cons p x : Fin (n + 1) → α) :=
      fun h => hinj (Fin.cons_injective_iff.mp h).2
    rw [if_neg hc]

theorem prod_tup_nonneg {S : Finset α} {w : α → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) {n : ℕ}
    {t : Fin n → α} (ht : t ∈ tupInj S n) : 0 ≤ ∏ l, w (t l) :=
  Finset.prod_nonneg fun l _ => hw _ ((mem_tupInj.mp ht).1 l)

theorem massa_nonneg {S : Finset α} {w : α → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (n : ℕ) :
    0 ≤ massa S w n :=
  Finset.sum_nonneg fun _ ht => prod_tup_nonneg hw ht

theorem massa_le {S : Finset α} {w : α → ℝ} (hw : ∀ p ∈ S, 0 ≤ w p) (n : ℕ) :
    massa S w n ≤ (∑ p ∈ S, w p) ^ n := by
  induction n with
  | zero => rw [massa_zero, pow_zero]
  | succ n ih =>
    rw [massa_succ, pow_succ]
    calc ∑ t ∈ tupInj S n, (∏ l, w (t l)) * ∑ p ∈ S.filter (fun p => ∀ l, t l ≠ p), w p
        ≤ ∑ t ∈ tupInj S n, (∏ l, w (t l)) * ∑ p ∈ S, w p := by
          refine Finset.sum_le_sum fun t ht => ?_
          refine mul_le_mul_of_nonneg_left ?_ (prod_tup_nonneg hw ht)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun p hp _ => hw p hp)
      _ = massa S w n * ∑ p ∈ S, w p := by unfold massa; rw [Finset.sum_mul]
      _ ≤ (∑ p ∈ S, w p) ^ n * ∑ p ∈ S, w p :=
          mul_le_mul_of_nonneg_right ih (Finset.sum_nonneg hw)

/-- A massa dos primos já usados por uma tupla é no máximo `n·m`. -/
theorem soma_usados_le {S : Finset α} {w : α → ℝ} {m : ℝ} (hwm : ∀ p ∈ S, w p ≤ m)
    (hm : 0 ≤ m) {n : ℕ} (t : Fin n → α) :
    ∑ p ∈ S.filter (fun p => ¬ ∀ l, t l ≠ p), w p ≤ n * m := by
  have hsub : S.filter (fun p => ¬ ∀ l, t l ≠ p) ⊆ Finset.univ.image t := by
    intro p hp
    rw [Finset.mem_filter] at hp
    push Not at hp
    obtain ⟨l, hl⟩ := hp.2
    exact Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩
  have hcard : (S.filter (fun p => ¬ ∀ l, t l ≠ p)).card ≤ n := by
    refine (Finset.card_le_card hsub).trans ?_
    exact Finset.card_image_le.trans (by simp)
  calc ∑ p ∈ S.filter (fun p => ¬ ∀ l, t l ≠ p), w p
      ≤ ∑ p ∈ S.filter (fun p => ¬ ∀ l, t l ≠ p), m :=
        Finset.sum_le_sum fun p hp => hwm p (Finset.mem_filter.mp hp).1
    _ = (S.filter (fun p => ¬ ∀ l, t l ≠ p)).card * m := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ n * m := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hm

/-- **Massa auxiliar (9.14)**: `1 − massa ≤ n(1 − Σ_S w) + n²m`. -/
theorem um_menos_massa_le {S : Finset α} {w : α → ℝ} {m : ℝ} (hw : ∀ p ∈ S, 0 ≤ w p)
    (hwm : ∀ p ∈ S, w p ≤ m) (hm : 0 ≤ m) (hσ : ∑ p ∈ S, w p ≤ 1) (n : ℕ) :
    1 - massa S w n ≤ n * (1 - ∑ p ∈ S, w p) + (n : ℝ) ^ 2 * m := by
  set σ := ∑ p ∈ S, w p with hσdef
  have hσ0 : 0 ≤ σ := Finset.sum_nonneg hw
  induction n with
  | zero => rw [massa_zero]; simp
  | succ n ih =>
    have hM0 := massa_nonneg hw n
    have hM1 : massa S w n ≤ 1 := (massa_le hw n).trans (pow_le_one₀ hσ0 hσ)
    -- massa (n+1) ≥ massa n · (σ − n m)
    have hstep : massa S w n * (σ - n * m) ≤ massa S w (n + 1) := by
      rw [massa_succ]
      unfold massa
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht => ?_
      refine mul_le_mul_of_nonneg_left ?_ (prod_tup_nonneg hw ht)
      have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => ∀ l, t l ≠ p) w
      have hus := soma_usados_le hwm hm t
      rw [← hσdef] at hsplit
      linarith
    have hnm : 0 ≤ (n : ℝ) * m := mul_nonneg (Nat.cast_nonneg n) hm
    have h1 : 1 - massa S w (n + 1) ≤ (1 - massa S w n) + (1 - σ) + n * m := by
      have : massa S w n * (1 - σ) ≤ 1 - σ := by
        have := mul_le_mul_of_nonneg_right hM1 (by linarith : (0 : ℝ) ≤ 1 - σ)
        linarith
      have : massa S w n * (n * m) ≤ n * m := by
        have := mul_le_mul_of_nonneg_right hM1 hnm
        linarith
      nlinarith
    push_cast
    nlinarith [ih]

/-- Para `0 ≤ a_i ≤ 1`: `1 − ∏ a_i ≤ Σ (1 − a_i)`. -/
theorem um_menos_prod_le {ι : Type*} (s : Finset ι) (a : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ a i)
    (h1 : ∀ i ∈ s, a i ≤ 1) : 1 - ∏ i ∈ s, a i ≤ ∑ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    have hP0 : 0 ≤ ∏ i ∈ s, a i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hP1 : ∏ i ∈ s, a i ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ih' := ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    have ha0 := h0 j (Finset.mem_insert_self j s)
    have ha1 := h1 j (Finset.mem_insert_self j s)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - a j) (by linarith : (0 : ℝ) ≤ 1 - ∏ i ∈ s, a i)]

/-- A soma sobre famílias de tuplas (uma por índice) de `∏_i ∏_l w_i` é `∏_i massa`. -/
theorem soma_pi_massa {ι : Type*} [Fintype ι] [DecidableEq ι] (S : ι → Finset α)
    (w : ι → α → ℝ) (n : ℕ) :
    ∑ dt ∈ Fintype.piFinset (fun i => tupInj (S i) n), ∏ i, ∏ l, w i (dt i l)
      = ∏ i, massa (S i) (w i) n := by
  unfold massa
  rw [Finset.prod_univ_sum]

end H1Lichtman

#print axioms H1Lichtman.insertNth_injective_iff
#print axioms H1Lichtman.massa_succ
#print axioms H1Lichtman.um_menos_massa_le
#print axioms H1Lichtman.um_menos_prod_le
#print axioms H1Lichtman.soma_pi_massa
