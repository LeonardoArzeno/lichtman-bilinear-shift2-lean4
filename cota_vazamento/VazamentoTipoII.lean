/-
# Tipo II do vazamento: subdivisão, sobras e os v com quadrado ativo   (12/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 12/12/2026: "confira a parte com Λ e feche a cota do vazamento, em lean".
  Ferramentas para passar da caixa (VazamentoBilinear.lean) à soma de tipo II com a restrição m·r ∈ (A, 2A]
  (Lichtman, Proposição 7.1, que lá usa Perron; aqui a restrição é tratada por subdivisão fina em m).

O QUE ESTÁ PROVADO (sem hipótese)
  * `conv_dupla`   : Σ_{n ∈ (A,B]} (c₁ * c₂)(n)·G(n) = Σ_{m,r ≤ B} [A < m·r ≤ B] c₁(m)c₂(r)G(m·r).
  * `soma_ladrilho`: a soma em (e(0), e(P)] é a soma das somas em (e(s), e(s+1)] (e monótona).
  * `subdiv_peca`  : para m ∈ (a, a'], a soma em r com A < m·r ≤ B difere da soma no núcleo
        r ∈ (A/a, B/a'] por no máximo as somas de |F| nas sobras (A/a', A/a] e (B/a', B/a].
  * `conta_pares`  : #{(m, r) : A < m·r ≤ 2A, D | m·r + 2} ≤ 2·(4A(1 + ln 2A)/D + 4·⌊√(2A)⌋ + 2).
  * `troca_padrao` : |gV h v · ψ_H(v) − (−1)^k · somaRamare(v)| ≤ [algum primo ativo p tem p² | v] · 2H·τ_Y(v).
-/
import VazamentoBilinear
import Mathlib.Tactic

open Filter MostradoresEHLonga

namespace CotaDoVazamento

local notation "μ" => ArithmeticFunction.moebius
local notation "Λ" => ArithmeticFunction.vonMangoldt

/-! ## 1. Convolução como soma dupla -/

theorem conv_dupla (c₁ c₂ : ArithmeticFunction ℝ) (G : ℕ → ℝ) (A B : ℕ) :
    ∑ n ∈ Finset.Ioc A B, (c₁ * c₂) n * G n
      = ∑ m ∈ Finset.Icc 1 B, ∑ r ∈ Finset.Icc 1 B,
          (if A < m * r ∧ m * r ≤ B then c₁ m * c₂ r * G (m * r) else 0) := by
  have e1 : ∀ n ∈ Finset.Ioc A B, (c₁ * c₂) n * G n
      = ∑ p ∈ n.divisorsAntidiagonal, c₁ p.1 * c₂ p.2 * G (p.1 * p.2) := by
    intro n _
    rw [ArithmeticFunction.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(Nat.mem_divisorsAntidiagonal.mp hp).1]
  have hdisj : ((Finset.Ioc A B : Finset ℕ) : Set ℕ).PairwiseDisjoint
      Nat.divisorsAntidiagonal := by
    intro n₁ _ n₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Nat.mem_divisorsAntidiagonal.mp hp1).1.symm.trans
      (Nat.mem_divisorsAntidiagonal.mp hp2).1)
  have hset : (Finset.Ioc A B).biUnion Nat.divisorsAntidiagonal
      = (Finset.Icc 1 B ×ˢ Finset.Icc 1 B).filter
          (fun p => A < p.1 * p.2 ∧ p.1 * p.2 ≤ B) := by
    ext ⟨m, r⟩
    simp only [Finset.mem_biUnion, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal,
      Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    constructor
    · rintro ⟨n, ⟨h1, h2⟩, h3, h4⟩
      subst h3
      have hm : 1 ≤ m := Nat.pos_of_ne_zero (fun h0 => h4 (by simp [h0]))
      have hr : 1 ≤ r := Nat.pos_of_ne_zero (fun h0 => h4 (by simp [h0]))
      have hmr : m ≤ m * r := by
        calc m = m * 1 := (mul_one m).symm
          _ ≤ m * r := Nat.mul_le_mul_left m hr
      have hrm : r ≤ m * r := by
        calc r = 1 * r := (one_mul r).symm
          _ ≤ m * r := Nat.mul_le_mul_right r hm
      exact ⟨⟨⟨hm, hmr.trans h2⟩, hr, hrm.trans h2⟩, h1, h2⟩
    · rintro ⟨⟨⟨hm, _⟩, hr, _⟩, h1, h2⟩
      exact ⟨m * r, ⟨h1, h2⟩, rfl, by positivity⟩
  rw [Finset.sum_congr rfl e1, ← Finset.sum_biUnion hdisj, hset, Finset.sum_filter,
    Finset.sum_product]

/-! ## 2. Ladrilhos -/

theorem soma_ladrilho (e : ℕ → ℕ) (he : Monotone e) (f : ℕ → ℝ) (P : ℕ) :
    ∑ m ∈ Finset.Ioc (e 0) (e P), f m
      = ∑ s ∈ Finset.range P, ∑ m ∈ Finset.Ioc (e s) (e (s + 1)), f m := by
  induction P with
  | zero => simp
  | succ P ih =>
    rw [Finset.sum_range_succ, ← ih,
      Finset.sum_Ioc_consecutive _ (he (Nat.zero_le P)) (he (Nat.le_succ P))]

/-! ## 3. Uma peça da subdivisão -/

theorem soma_ite_mem_le (S L : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ r, 0 ≤ f r) :
    ∑ r ∈ S, (if r ∈ L then f r else 0) ≤ ∑ r ∈ L, f r := by
  rw [← Finset.sum_filter]
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => (Finset.mem_filter.mp hr).2)
    (fun r _ _ => hf r)

theorem subdiv_peca (F Fb : ℕ → ℕ → ℝ) (hF : ∀ m r, |F m r| ≤ Fb m r)
    {a a' A B : ℕ} (ha : 1 ≤ a) :
    |∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Icc 1 B,
        (if A < m * r ∧ m * r ≤ B then F m r else 0)
      - ∑ m ∈ Finset.Ioc a a', ∑ r ∈ Finset.Ioc (A / a) (B / a'), F m r|
      ≤ ∑ m ∈ Finset.Ioc a a', (∑ r ∈ Finset.Ioc (A / a') (A / a), Fb m r
          + ∑ r ∈ Finset.Ioc (B / a') (B / a), Fb m r) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  have hm' := Finset.mem_Ioc.mp hm
  have hFb : ∀ r, 0 ≤ Fb m r := fun r => (abs_nonneg _).trans (hF m r)
  have hcore : Finset.Ioc (A / a) (B / a') ⊆ Finset.Icc 1 B := by
    intro r hr
    have := Finset.mem_Ioc.mp hr
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) this.1),
      this.2.trans (Nat.div_le_self B a')⟩
  have hcore_ind : ∀ r ∈ Finset.Ioc (A / a) (B / a'), A < m * r ∧ m * r ≤ B := by
    intro r hr
    have hr' := Finset.mem_Ioc.mp hr
    constructor
    · calc A < a * (A / a + 1) := Nat.lt_mul_div_succ A (by omega)
        _ ≤ a * r := Nat.mul_le_mul_left a hr'.1
        _ ≤ m * r := Nat.mul_le_mul_right r hm'.1.le
    · calc m * r ≤ a' * r := Nat.mul_le_mul_right r hm'.2
        _ ≤ a' * (B / a') := Nat.mul_le_mul_left a' hr'.2
        _ ≤ B := Nat.mul_div_le B a'
  have e : ∑ r ∈ Finset.Ioc (A / a) (B / a'), F m r
      = ∑ r ∈ Finset.Icc 1 B, (if r ∈ Finset.Ioc (A / a) (B / a') then F m r else 0) := by
    rw [← Finset.sum_filter]
    congr 1
    ext r
    simp only [Finset.mem_filter]
    constructor
    · intro hr; exact ⟨hcore hr, hr⟩
    · intro hr; exact hr.2
  rw [e, ← Finset.sum_sub_distrib]
  calc |∑ r ∈ Finset.Icc 1 B, ((if A < m * r ∧ m * r ≤ B then F m r else 0)
          - (if r ∈ Finset.Ioc (A / a) (B / a') then F m r else 0))|
      ≤ ∑ r ∈ Finset.Icc 1 B, |(if A < m * r ∧ m * r ≤ B then F m r else 0)
          - (if r ∈ Finset.Ioc (A / a) (B / a') then F m r else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r ∈ Finset.Icc 1 B, ((if r ∈ Finset.Ioc (A / a') (A / a) then Fb m r else 0)
          + (if r ∈ Finset.Ioc (B / a') (B / a) then Fb m r else 0)) := by
        refine Finset.sum_le_sum fun r _ => ?_
        have h1 : 0 ≤ (if r ∈ Finset.Ioc (A / a') (A / a) then Fb m r else 0) := by
          split_ifs
          · exact hFb r
          · exact le_rfl
        have h2 : 0 ≤ (if r ∈ Finset.Ioc (B / a') (B / a) then Fb m r else 0) := by
          split_ifs
          · exact hFb r
          · exact le_rfl
        by_cases hc : r ∈ Finset.Ioc (A / a) (B / a')
        · rw [ite_eq_left (hcore_ind r hc), ite_eq_left hc, sub_self, abs_zero]
          linarith
        · by_cases hin : A < m * r ∧ m * r ≤ B
          · rw [ite_eq_left hin, ite_eq_right hc, sub_zero]
            have hc' := hc
            rw [Finset.mem_Ioc, not_and_or, not_lt, not_le] at hc'
            rcases hc' with h3 | h3
            · have hL : r ∈ Finset.Ioc (A / a') (A / a) := by
                refine Finset.mem_Ioc.mpr ⟨?_, h3⟩
                rw [Nat.div_lt_iff_lt_mul (by omega)]
                calc A < m * r := hin.1
                  _ ≤ a' * r := Nat.mul_le_mul_right r hm'.2
                  _ = r * a' := mul_comm _ _
              rw [ite_eq_left hL]
              linarith [hF m r]
            · have hL : r ∈ Finset.Ioc (B / a') (B / a) := by
                refine Finset.mem_Ioc.mpr ⟨h3, ?_⟩
                rw [Nat.le_div_iff_mul_le (by omega)]
                calc r * a = a * r := mul_comm _ _
                  _ ≤ m * r := Nat.mul_le_mul_right r hm'.1.le
                  _ ≤ B := hin.2
              rw [ite_eq_left hL]
              linarith [hF m r]
          · rw [ite_eq_right hin, ite_eq_right hc, sub_self, abs_zero]
            linarith
    _ ≤ ∑ r ∈ Finset.Ioc (A / a') (A / a), Fb m r + ∑ r ∈ Finset.Ioc (B / a') (B / a), Fb m r := by
        rw [Finset.sum_add_distrib]
        exact add_le_add (soma_ite_mem_le _ _ _ hFb) (soma_ite_mem_le _ _ _ hFb)

/-! ## 4. Contagem de pares (hipérbole) -/

theorem conta_eixo (A D u : ℕ) (hD : 0 < D) (hu : 1 ≤ u) :
    (((Finset.Icc 1 (2 * A)).filter (fun v => A < u * v ∧ u * v ≤ 2 * A ∧ D ∣ u * v + 2)).card : ℝ)
      ≤ 2 * ((A : ℝ) / u + 1) / D + 2 := by
  have hsub : (Finset.Icc 1 (2 * A)).filter (fun v => A < u * v ∧ u * v ≤ 2 * A ∧ D ∣ u * v + 2)
      ⊆ (Finset.Ioc (A / u) (2 * A / u)).filter (fun v => D ∣ u * v + 2) := by
    intro v hv
    rw [Finset.mem_filter] at hv ⊢
    refine ⟨Finset.mem_Ioc.mpr ⟨?_, ?_⟩, hv.2.2.2⟩
    · rw [Nat.div_lt_iff_lt_mul (by omega)]; rw [mul_comm]; exact hv.2.1
    · rw [Nat.le_div_iff_mul_le (by omega)]; rw [mul_comm]; exact hv.2.2.1
  have h1 := card_dvd_mul_add_two_le (A / u) (2 * A / u) D u hD
  have h2 : ((2 * A / u - A / u : ℕ) : ℝ) ≤ (A : ℝ) / u + 1 := by
    have hu0 : (0 : ℝ) < u := by exact_mod_cast hu
    have e1 : ((2 * A / u : ℕ) : ℝ) ≤ (2 * A : ℝ) / u := by
      have := Nat.cast_div_le (m := 2 * A) (n := u) (α := ℝ); push_cast at this; exact this
    have e2 : (A : ℝ) / u - 1 ≤ ((A / u : ℕ) : ℝ) := by
      have := Nat.lt_div_mul_add (a := A) (by omega : 0 < u)
      rw [div_sub_one hu0.ne', div_le_iff₀ hu0]
      have : (A : ℝ) < (A / u : ℕ) * u + u := by exact_mod_cast this
      linarith
    rcases le_total (A / u) (2 * A / u) with h | h
    · rw [Nat.cast_sub h]
      have : (2 * A : ℝ) / u = 2 * ((A : ℝ) / u) := by ring
      linarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      have : (0 : ℝ) ≤ (A : ℝ) / u := by positivity
      linarith
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  calc (((Finset.Icc 1 (2 * A)).filter
          (fun v => A < u * v ∧ u * v ≤ 2 * A ∧ D ∣ u * v + 2)).card : ℝ)
      ≤ (((Finset.Ioc (A / u) (2 * A / u)).filter (fun v => D ∣ u * v + 2)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ 2 * ((2 * A / u - A / u : ℕ) : ℝ) / D + 2 := h1
    _ ≤ 2 * ((A : ℝ) / u + 1) / D + 2 := by
        have : 2 * ((2 * A / u - A / u : ℕ) : ℝ) ≤ 2 * ((A : ℝ) / u + 1) := by linarith
        have := div_le_div_of_nonneg_right this hD0.le
        linarith

/-- A condição de par: `A < m·r ≤ 2A` e `D | m·r + 2`. -/
def condPar (A D m r : ℕ) : Prop := A < m * r ∧ m * r ≤ 2 * A ∧ D ∣ m * r + 2

instance (A D m r : ℕ) : Decidable (condPar A D m r) := by unfold condPar; infer_instance

theorem condPar_comm (A D m r : ℕ) : condPar A D m r ↔ condPar A D r m := by
  unfold condPar; rw [mul_comm m r]

/-- **Pares**: #{(m, r) ∈ [1, 2A]² : A < m·r ≤ 2A, D | m·r + 2} ≤ 2·Σ_{u ≤ ⌊√(2A)⌋} (2(A/u + 1)/D + 2). -/
theorem conta_pares (A D : ℕ) (hD : 0 < D) :
    ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
        (if condPar A D m r then (1 : ℝ) else 0)
      ≤ 2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / D + 2) := by
  have hpos : ∀ (c : Prop) [Decidable c], (0 : ℝ) ≤ (if c then (1 : ℝ) else 0) := by
    intro c _; split_ifs <;> norm_num
  have hsplit : ∀ m ∈ Finset.Icc 1 (2 * A), ∀ r ∈ Finset.Icc 1 (2 * A),
      (if condPar A D m r then (1 : ℝ) else 0)
        ≤ (if m ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0)
          + (if r ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0) := by
    intro m _ r _
    by_cases hp : condPar A D m r
    · by_cases hm : m ≤ Nat.sqrt (2 * A)
      · rw [ite_eq_left hp, ite_eq_left ⟨hm, hp⟩]
        linarith [hpos (r ≤ Nat.sqrt (2 * A) ∧ condPar A D m r)]
      · by_cases hr : r ≤ Nat.sqrt (2 * A)
        · rw [ite_eq_left hp, ite_eq_right (fun h => hm h.1), ite_eq_left ⟨hr, hp⟩]
          norm_num
        · exfalso
          push Not at hm hr
          have h3 : (Nat.sqrt (2 * A) + 1) * (Nat.sqrt (2 * A) + 1) ≤ m * r :=
            Nat.mul_le_mul hm hr
          have h4 : 2 * A < (Nat.sqrt (2 * A) + 1) * (Nat.sqrt (2 * A) + 1) :=
            Nat.lt_succ_sqrt (2 * A)
          exact absurd hp.2.1 (by omega)
    · rw [ite_eq_right hp]
      linarith [hpos (m ≤ Nat.sqrt (2 * A) ∧ condPar A D m r),
        hpos (r ≤ Nat.sqrt (2 * A) ∧ condPar A D m r)]
  have hpart : ∀ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), ∑ v ∈ Finset.Icc 1 (2 * A),
      (if condPar A D u v then (1 : ℝ) else 0) ≤ 2 * ((A : ℝ) / u + 1) / D + 2 := by
    intro u hu
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact conta_eixo A D u hD (Finset.mem_Icc.mp hu).1
  have hRA : Nat.sqrt (2 * A) ≤ 2 * A := Nat.sqrt_le_self _
  have hS1 : ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
      (if m ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0)
      = ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), ∑ v ∈ Finset.Icc 1 (2 * A),
          (if condPar A D u v then (1 : ℝ) else 0) := by
    symm
    rw [← Finset.sum_subset (Finset.Icc_subset_Icc le_rfl hRA)]
    · refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun r _ => ?_
      have hmR := (Finset.mem_Icc.mp hm).2
      by_cases hp : condPar A D m r
      · rw [ite_eq_left hp, ite_eq_left ⟨hmR, hp⟩]
      · rw [ite_eq_right hp, ite_eq_right (fun h => hp h.2)]
    · intro m hm hmn
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [ite_eq_right]
      intro h
      exact hmn (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, h.1⟩)
  have hS2 : ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
      (if r ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0)
      = ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
      (if m ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_
    by_cases h1 : m ≤ Nat.sqrt (2 * A) ∧ condPar A D r m
    · rw [ite_eq_left h1, ite_eq_left ⟨h1.1, (condPar_comm A D r m).mp h1.2⟩]
    · have h2 : ¬ (m ≤ Nat.sqrt (2 * A) ∧ condPar A D m r) :=
        fun h => h1 ⟨h.1, (condPar_comm A D m r).mp h.2⟩
      rw [ite_eq_right h1, ite_eq_right h2]
  calc ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
        (if condPar A D m r then (1 : ℝ) else 0)
      ≤ ∑ m ∈ Finset.Icc 1 (2 * A), ∑ r ∈ Finset.Icc 1 (2 * A),
          ((if m ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0)
            + (if r ≤ Nat.sqrt (2 * A) ∧ condPar A D m r then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun r hr => hsplit m hm r hr
    _ = 2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), ∑ v ∈ Finset.Icc 1 (2 * A),
          (if condPar A D u v then (1 : ℝ) else 0) := by
        simp_rw [Finset.sum_add_distrib]
        rw [hS2, hS1]; ring
    _ ≤ 2 * ∑ u ∈ Finset.Icc 1 (Nat.sqrt (2 * A)), (2 * ((A : ℝ) / u + 1) / D + 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpart) (by norm_num)

/-! ## 5. A troca do padrão pela soma de Ramaré -/

/-- `v` tem o quadrado de algum primo ativo. -/
def ruim (α x : ℝ) (J : Finset ℕ) (v : ℕ) : Prop := ∃ j ∈ J, ∃ p ∈ Pint α x j, p ^ 2 ∣ v

noncomputable instance (α x : ℝ) (J : Finset ℕ) (v : ℕ) : Decidable (ruim α x J v) := by
  unfold ruim; infer_instance

theorem troca_padrao {α x : ℝ} (hx : 1 ≤ x) {h : ℕ → ℝ} {Y Hm : ℝ}
    (hY : ∀ k : ℕ, Y ≤ k → h k = 0) (hH : ∀ k, |h k| ≤ Hm)
    {B k : ℕ} {H : Finset ℕ} (hHB : H ⊆ Finset.Icc 1 B) (hHt : tipico k H)
    (hJY : ∀ j ∈ ativo k H, ∀ p ∈ Pint α x j, Y ≤ p) {v : ℕ} (hv : v ≠ 0) :
    |gV h v * padrao α x B H v
        - (-1) ^ k * somaRamare α x h (ativo k H) (passivo α x B k H) v|
      ≤ (if ruim α x (ativo k H) v then
          2 * Hm * ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) else 0) := by
  have hJ1 : ∀ j ∈ ativo k H, 1 ≤ j := fun j hj =>
    (Finset.mem_Icc.mp (hHB ((ativo_spec hHt).1 hj))).1
  have hcard : (ativo k H).card = k := (ativo_spec hHt).2.1
  by_cases hr : ruim α x (ativo k H) v
  · rw [ite_eq_left hr]
    have hHm : 0 ≤ Hm := (abs_nonneg _).trans (hH 0)
    have h1 : |gV h v * padrao α x B H v|
        ≤ Hm * ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := by
      rw [abs_mul]
      have hp0 := padrao_nonneg (α := α) (x := x) B H v
      have hp1 : padrao α x B H v ≤ 1 := by
        rw [padrao_eq hHt]
        calc (∏ j ∈ ativo k H, uu α x j v) * passivo α x B k H v ≤ 1 * 1 := by
              apply mul_le_mul _ (passivo_le_one B k H v) (passivo_nonneg B k H v) zero_le_one
              exact Finset.prod_le_one₀ (fun j _ => uu_nonneg j v) (fun j _ => uu_le_one j v)
          _ = 1 := one_mul 1
      rw [abs_of_nonneg hp0]
      calc |gV h v| * padrao α x B H v ≤ |gV h v| * 1 :=
            mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
        _ = |gV h v| := mul_one _
        _ ≤ _ := abs_gV_le hY hH v
    have h2 : |(-1 : ℝ) ^ k * somaRamare α x h (ativo k H) (passivo α x B k H) v|
        ≤ Hm * ((v.divisors.filter (fun k : ℕ => (k : ℝ) < Y)).card : ℝ) := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      exact ramare_cota hx hY hH hJ1 (passivo_abs_le B k H) hv
    calc |gV h v * padrao α x B H v - (-1) ^ k * somaRamare α x h (ativo k H) (passivo α x B k H) v|
        ≤ |gV h v * padrao α x B H v|
          + |(-1 : ℝ) ^ k * somaRamare α x h (ativo k H) (passivo α x B k H) v| := abs_sub _ _
      _ ≤ _ := by linarith
  · rw [ite_eq_right hr]
    have hsq : ∀ j ∈ ativo k H, ∀ p ∈ Pint α x j, ¬ p ^ 2 ∣ v := by
      intro j hj p hp hd; exact hr ⟨j, hj, p, hp, hd⟩
    have hphi : ∀ j ∈ ativo k H, ∀ p ∈ Pint α x j, ∀ w,
        passivo α x B k H (p * w) = passivo α x B k H w :=
      fun j hj p hp w => passivo_mul hx hHB hHt hj hp w
    have e := ramare_bom hx hY hJ1 hJY hphi hv hsq
    rw [hcard] at e
    rw [padrao_eq hHt, ← mul_assoc, e, sub_self, abs_zero]

end CotaDoVazamento

#print axioms CotaDoVazamento.conv_dupla
#print axioms CotaDoVazamento.subdiv_peca
#print axioms CotaDoVazamento.conta_pares
#print axioms CotaDoVazamento.troca_padrao
