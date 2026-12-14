/-
# A distinção global dos nascimentos: fórmula de produto e expansão por posto   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Primeira peça genérica do §11
  de Lichtman (prova da Prop. 9.6, que remete ao argumento do posto de colisão do preprint da OpenAI,
  §4.8). No lugar da identidade de Möbius (4.44) deles uso a fórmula de produto abaixo, que dá a mesma
  expansão por posto (cada termo de posto r tem r restrições de igualdade).

DEFINIÇÕES
  val : Fin n → Option ℕ   os valores dos nascimentos nos endereços (none = endereço não feito).
  distintos val            : valores feitos dois a dois distintos.
  igual val a b            : a e b feitos com o mesmo valor.
  florestas n              = {φ : Fin n → Option (Fin n) : φ a = some b ⟹ b < a}  (cada endereço aponta
                             para um endereço anterior ou para nada).
  posto φ                  = #{a : φ a ≠ none}.
  termoF X φ               = ∏_a (1 se φ a = none; X a b se φ a = some b).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `ind_distintos` : [distintos val] = ∏_a (1 − Σ_{b<a} [igual val a b])   (em qualquer anel comutativo).
  * `expande_florestas` : ∏_a (1 − Σ_{b<a} X a b) = Σ_{φ ∈ florestas n} (−1)^{posto φ}·termoF X φ.
  * `soma_pot_posto` : Σ_{φ ∈ florestas n} y^{posto φ} ≤ (1 + y·n)^n  (y ≥ 0).
  * `conta_posto` : #{φ ∈ florestas n : posto φ = r} ≤ 3·n^{2r}   (n ≥ 1).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses.
-/
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

open Finset

namespace H1Lichtman

/-! ## 1. Distinção e igualdade -/

/-- Os valores feitos são dois a dois distintos. -/
def distintos {n : ℕ} (val : Fin n → Option ℕ) : Prop :=
  ∀ a b : Fin n, a ≠ b → ∀ p : ℕ, val a = some p → val b ≠ some p

/-- `a` e `b` feitos com o mesmo valor. -/
def igual {n : ℕ} (val : Fin n → Option ℕ) (a b : Fin n) : Prop :=
  ∃ p : ℕ, val a = some p ∧ val b = some p

instance {n : ℕ} (val : Fin n → Option ℕ) : Decidable (distintos val) := by
  unfold distintos; infer_instance

instance {n : ℕ} (val : Fin n → Option ℕ) (a b : Fin n) : Decidable (igual val a b) := by
  unfold igual
  cases h : val a with
  | none => exact isFalse (by simp)
  | some p => exact decidable_of_iff (val b = some p) (by simp)

theorem igual_symm {n : ℕ} {val : Fin n → Option ℕ} {a b : Fin n} (h : igual val a b) :
    igual val b a := by
  obtain ⟨p, h1, h2⟩ := h; exact ⟨p, h2, h1⟩

theorem distintos_iff {n : ℕ} (val : Fin n → Option ℕ) :
    distintos val ↔ ∀ a b : Fin n, a ≠ b → ¬ igual val a b := by
  constructor
  · rintro h a b hab ⟨p, h1, h2⟩
    exact h a b hab p h1 h2
  · intro h a b hab p h1 h2
    exact h a b hab ⟨p, h1, h2⟩

/-! ## 2. A fórmula de produto -/

/-- Restrição aos primeiros `n` endereços. -/
theorem distintos_succ {n : ℕ} (val : Fin (n + 1) → Option ℕ) :
    distintos val ↔ distintos (val ∘ Fin.castSucc) ∧
      ∀ b : Fin n, ¬ igual val (Fin.last n) (Fin.castSucc b) := by
  rw [distintos_iff, distintos_iff]
  constructor
  · intro h
    refine ⟨fun a b hab hig => h _ _ ?_ hig, fun b hig => h _ _ ?_ hig⟩
    · intro e; exact hab (Fin.castSucc_injective _ e)
    · exact (Fin.castSucc_lt_last b).ne'
  · rintro ⟨h1, h2⟩ a b hab hig
    rcases Fin.eq_castSucc_or_eq_last a with ⟨a', rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · exact h1 a' b' (fun e => hab (by rw [e])) hig
      · exact h2 a' (igual_symm hig)
    · rcases Fin.eq_castSucc_or_eq_last b with ⟨b', rfl⟩ | rfl
      · exact h2 b' hig
      · exact hab rfl

/-- Com os anteriores distintos, há no máximo um anterior igual ao último. -/
theorem card_iguais_le {n : ℕ} {val : Fin (n + 1) → Option ℕ}
    (h : distintos (val ∘ Fin.castSucc)) :
    (Finset.univ.filter (fun b : Fin n => igual val (Fin.last n) (Fin.castSucc b))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro b hb c hc
  by_contra hbc
  have hb' := (Finset.mem_filter.mp hb).2
  have hc' := (Finset.mem_filter.mp hc).2
  obtain ⟨p, h1, h2⟩ := hb'
  obtain ⟨q, h3, h4⟩ := hc'
  rw [h1] at h3
  cases h3
  exact h b c hbc p h2 h4

/-- **Fórmula de produto**: `[distintos] = ∏_a (1 − Σ_{b<a} [igual a b])`. -/
theorem ind_distintos {R : Type*} [CommRing R] :
    ∀ {n : ℕ} (val : Fin n → Option ℕ),
      (if distintos val then (1 : R) else 0) =
        ∏ a : Fin n, (1 - ∑ b ∈ Finset.univ.filter (fun b : Fin n => b < a),
          (if igual val a b then (1 : R) else 0))
  | 0, val => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have : distintos val := fun a => a.elim0
    simp [this]
  | n + 1, val => by
    rw [Fin.prod_univ_castSucc]
    have ih := ind_distintos (R := R) (val ∘ Fin.castSucc)
    -- os fatores dos primeiros n endereços
    have hfat : ∀ a : Fin n,
        (1 - ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => b < Fin.castSucc a),
          (if igual val (Fin.castSucc a) b then (1 : R) else 0))
        = (1 - ∑ b ∈ Finset.univ.filter (fun b : Fin n => b < a),
          (if igual (val ∘ Fin.castSucc) a b then (1 : R) else 0)) := by
      intro a
      congr 1
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      have hl : ¬ (Fin.last n < Fin.castSucc a) := not_lt.mpr (Fin.castSucc_lt_last a).le
      simp only [hl, ↓reduceIte, add_zero, Fin.castSucc_lt_castSucc_iff]
      rfl
    rw [Finset.prod_congr rfl (fun a _ => hfat a), ← ih]
    -- o último fator
    have hlast : ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => b < Fin.last n),
        (if igual val (Fin.last n) b then (1 : R) else 0)
        = ∑ b : Fin n, (if igual val (Fin.last n) (Fin.castSucc b) then (1 : R) else 0) := by
      rw [Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.castSucc_lt_last, ↓reduceIte, lt_self_iff_false, add_zero]
    rw [hlast, Finset.sum_boole]
    by_cases hd : distintos (val ∘ Fin.castSucc)
    · simp only [hd, ↓reduceIte, one_mul]
      have hc := card_iguais_le hd
      rcases Nat.lt_or_ge (Finset.univ.filter
          (fun b : Fin n => igual val (Fin.last n) (Fin.castSucc b))).card 1 with h0 | h1
      · have h0' : (Finset.univ.filter
            (fun b : Fin n => igual val (Fin.last n) (Fin.castSucc b))).card = 0 := by omega
        rw [h0']
        have hnone : ∀ b : Fin n, ¬ igual val (Fin.last n) (Fin.castSucc b) := by
          intro b hb
          have : b ∈ Finset.univ.filter
              (fun b : Fin n => igual val (Fin.last n) (Fin.castSucc b)) := by simp [hb]
          rw [Finset.card_eq_zero.mp h0'] at this
          exact absurd this (Finset.notMem_empty b)
        simp [(distintos_succ val).mpr ⟨hd, hnone⟩]
      · have h1' : (Finset.univ.filter
            (fun b : Fin n => igual val (Fin.last n) (Fin.castSucc b))).card = 1 := by omega
        rw [h1']
        obtain ⟨b, hb⟩ := Finset.card_eq_one.mp h1'
        have hb' : igual val (Fin.last n) (Fin.castSucc b) := by
          have : b ∈ Finset.univ.filter
              (fun b : Fin n => igual val (Fin.last n) (Fin.castSucc b)) := by rw [hb]; simp
          exact (Finset.mem_filter.mp this).2
        have hnd : ¬ distintos val := fun h => ((distintos_succ val).mp h).2 b hb'
        simp [hnd]
    · have hnd : ¬ distintos val := fun h => hd ((distintos_succ val).mp h).1
      simp [hd, hnd]

/-! ## 3. A expansão em florestas -/

/-- As florestas de restrições: cada endereço aponta para um anterior ou para nada. -/
def florestas (n : ℕ) : Finset (Fin n → Option (Fin n)) :=
  Fintype.piFinset (fun a : Fin n => insertNone (Finset.univ.filter (fun b : Fin n => b < a)))

/-- O posto de uma floresta. -/
def posto {n : ℕ} (φ : Fin n → Option (Fin n)) : ℕ :=
  (Finset.univ.filter (fun a : Fin n => φ a ≠ none)).card

/-- O fator de uma opção. -/
def fatorF {n : ℕ} {R : Type*} [CommRing R] (X : Fin n → Fin n → R) (a : Fin n) :
    Option (Fin n) → R
  | none => 1
  | some b => X a b

/-- O termo de uma floresta. -/
def termoF {n : ℕ} {R : Type*} [CommRing R] (X : Fin n → Fin n → R) (φ : Fin n → Option (Fin n)) :
    R := ∏ a : Fin n, fatorF X a (φ a)

/-- O sinal de uma opção. -/
def sinalF {n : ℕ} {R : Type*} [CommRing R] : Option (Fin n) → R
  | none => 1
  | some _ => -1

theorem prod_sinal {n : ℕ} {R : Type*} [CommRing R] (φ : Fin n → Option (Fin n)) :
    ∏ a : Fin n, (sinalF (R := R) (φ a)) = (-1) ^ posto φ := by
  unfold posto
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin n => φ a ≠ none)]
  have h1 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => φ a ≠ none), sinalF (R := R) (φ a)
      = ∏ _a ∈ Finset.univ.filter (fun a : Fin n => φ a ≠ none), (-1 : R) := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have := (Finset.mem_filter.mp ha).2
    cases h : φ a with
    | none => exact absurd h this
    | some b => rfl
  have h2 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => ¬ φ a ≠ none), sinalF (R := R) (φ a) = 1 := by
    refine Finset.prod_eq_one (fun a ha => ?_)
    have := (Finset.mem_filter.mp ha).2
    push Not at this
    rw [this]; rfl
  rw [h1, h2, mul_one, Finset.prod_const]

/-- **Expansão em florestas**: `∏_a (1 − Σ_{b<a} X a b) = Σ_φ (−1)^{posto φ}·termoF X φ`. -/
theorem expande_florestas {n : ℕ} {R : Type*} [CommRing R] (X : Fin n → Fin n → R) :
    ∏ a : Fin n, (1 - ∑ b ∈ Finset.univ.filter (fun b : Fin n => b < a), X a b)
      = ∑ φ ∈ florestas n, (-1) ^ posto φ * termoF X φ := by
  have h : ∀ a : Fin n, (1 - ∑ b ∈ Finset.univ.filter (fun b : Fin n => b < a), X a b)
      = ∑ o ∈ insertNone (Finset.univ.filter (fun b : Fin n => b < a)),
          sinalF (R := R) o * fatorF X a o := by
    intro a
    rw [Finset.sum_insertNone]
    simp only [sinalF, fatorF, one_mul, neg_one_mul, Finset.sum_neg_distrib]
    ring
  rw [Finset.prod_congr rfl (fun a _ => h a), Finset.prod_univ_sum]
  unfold florestas
  refine Finset.sum_congr rfl (fun φ _ => ?_)
  rw [Finset.prod_mul_distrib, prod_sinal]
  rfl

/-! ## 4. Contagem por posto -/

theorem pot_posto {n : ℕ} (y : ℝ) (φ : Fin n → Option (Fin n)) :
    ∏ a : Fin n, (match φ a with | none => (1 : ℝ) | some _ => y) = y ^ posto φ := by
  unfold posto
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a : Fin n => φ a ≠ none)]
  have h1 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => φ a ≠ none),
      (match φ a with | none => (1 : ℝ) | some _ => y)
      = ∏ _a ∈ Finset.univ.filter (fun a : Fin n => φ a ≠ none), y := by
    refine Finset.prod_congr rfl (fun a ha => ?_)
    have := (Finset.mem_filter.mp ha).2
    cases h : φ a with
    | none => exact absurd h this
    | some b => rfl
  have h2 : ∏ a ∈ Finset.univ.filter (fun a : Fin n => ¬ φ a ≠ none),
      (match φ a with | none => (1 : ℝ) | some _ => y) = 1 := by
    refine Finset.prod_eq_one (fun a ha => ?_)
    have := (Finset.mem_filter.mp ha).2
    push Not at this
    rw [this]
  rw [h1, h2, mul_one, Finset.prod_const]

/-- `Σ_φ y^{posto φ} ≤ (1 + y·n)^n`. -/
theorem soma_pot_posto {n : ℕ} {y : ℝ} (hy : 0 ≤ y) :
    ∑ φ ∈ florestas n, y ^ posto φ ≤ (1 + y * n) ^ n := by
  have h : ∀ a : Fin n, ∑ o ∈ insertNone (Finset.univ.filter (fun b : Fin n => b < a)),
      (match o with | none => (1 : ℝ) | some _ => y) ≤ 1 + y * n := by
    intro a
    rw [Finset.sum_insertNone]
    simp only [Finset.sum_const, nsmul_eq_mul]
    have : ((Finset.univ.filter (fun b : Fin n => b < a)).card : ℝ) ≤ n := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun b : Fin n => b < a)
      rw [Finset.card_univ, Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith
  calc ∑ φ ∈ florestas n, y ^ posto φ
      = ∑ φ ∈ florestas n, ∏ a : Fin n, (match φ a with | none => (1 : ℝ) | some _ => y) := by
        refine Finset.sum_congr rfl (fun φ _ => (pot_posto y φ).symm)
    _ = ∏ a : Fin n, ∑ o ∈ insertNone (Finset.univ.filter (fun b : Fin n => b < a)),
          (match o with | none => (1 : ℝ) | some _ => y) := by
        rw [Finset.prod_univ_sum]; rfl
    _ ≤ ∏ _a : Fin n, (1 + y * n) := by
        apply Finset.prod_le_prod₀
        · intro a _
          apply Finset.sum_nonneg
          intro o _
          cases o with
          | none => norm_num
          | some _ => exact hy
        · intro a _; exact h a
    _ = (1 + y * n) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Contagem por posto**: `#{φ : posto φ = r} ≤ 3·n^{2r}` (n ≥ 1). -/
theorem conta_posto {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    (((florestas n).filter (fun φ => posto φ = r)).card : ℝ) ≤ 3 * (n : ℝ) ^ (2 * r) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set y : ℝ := 1 / ((n : ℝ) ^ 2) with hy
  have hy0 : 0 ≤ y := by positivity
  have h1 : (((florestas n).filter (fun φ => posto φ = r)).card : ℝ) * y ^ r
      ≤ ∑ φ ∈ florestas n, y ^ posto φ := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro φ _
    split_ifs with h
    · rw [h]; simp
    · positivity
  have h2 := soma_pot_posto (n := n) hy0
  have h3 : (1 + y * n) ^ n ≤ 3 := by
    have e : y * n = 1 / n := by rw [hy]; field_simp
    rw [e]
    have := Real.add_one_le_exp (1 / (n : ℝ))
    have h4 : (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / n)) ^ n := by
      apply pow_le_pow_left₀ (by positivity); linarith
    have h5 : (Real.exp (1 / (n : ℝ))) ^ n = Real.exp 1 := by
      rw [← Real.exp_nat_mul]; congr 1; field_simp
    have h6 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    linarith
  have hyr : 0 < y ^ r := by positivity
  have h7 : (((florestas n).filter (fun φ => posto φ = r)).card : ℝ) ≤ 3 / y ^ r := by
    rw [le_div_iff₀ hyr]; linarith
  have h8 : 3 / y ^ r = 3 * (n : ℝ) ^ (2 * r) := by
    rw [hy, one_div, inv_pow, div_inv_eq_mul, ← pow_mul]
  linarith

end H1Lichtman

#print axioms H1Lichtman.ind_distintos
#print axioms H1Lichtman.expande_florestas
#print axioms H1Lichtman.conta_posto
