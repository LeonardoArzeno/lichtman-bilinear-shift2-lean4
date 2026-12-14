/-
# A média de um passeio relativo sobre as bases   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Sexta peça do item (d) da etapa 1.3 (média nas bases,
  Lichtman Prop. 10.2 para um passeio relativo fixo): somando sobre as bases primitivas v, a
  discrepância entre o peso verdadeiro ∏[p | x(G(v)w_{nasc(p)})] e o médio ∏ 1/(p+1), com as
  condições de caixa e os testes de bom estado, é pequena: a malha de K células em r, a Cor. 10.1 nas
  células boas, e a contagem das células ruins (perto de τ_j = 1/32 ou com ponto crítico dos testes).

DEFINIÇÕES
  nRuins Fam = Σ_j (2 + 2·Σ_{(q,δ) ∈ Fam j} 2(2|q|·1024 + 2|δ| + 1))  (o número de células ruins admitido).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `card_le_two_of_adj` : um conjunto de naturais com elementos a distância ≤ 1 tem ≤ 2 elementos.
  * `conta_B1` : no máximo 2 células com lo_j < 1/32 ≤ 1/16 ≤ hi_j (a raiz de τ_j = 1/32).
  * `mob_janela` : |M(r') − M(r)| ≤ 1024 para r, r' ∈ [0, 1] com τ ≥ 1/32.
  * `conta_B2` : no máximo 2·Σ_{(q,δ)} 2(2|q|·1024 + 2|δ| + 1) células regulares com ponto crítico
    (M_j é crescente; cada ponto crítico está em ≤ 2 células; todos numa janela de comprimento 2048).
  * `media_passeio` : com w_0 = (1, 0), det(w_j, ŵ_j) = 1, |w_{j,2}| ≤ W, B_j constante entre os
    pontos críticos de Fam j:
      |#(fbox ∧ testes ∧ div) − π·#(fbox ∧ testes)| ≤
        K·(12E + 120π·A·B₀·larg(W)·(6/π²)/K) + nRuins·(30π·A·B₀·(6/π²)/K + 2E),
    E = C·A·B₀·(∏p)^5·min(A, B₀)^{−θ},  larg(W) = 16384·W/K + 64·W/(A·B₀).

HIPÓTESES (não provadas aqui)
  * `Cor101 C θ` com C ≥ 0 (Lichtman Cor. 10.1; em H13Cor101 ela vem do Lema A.1 de Lü–Wang–Wu).
  * A, B₀ ≥ 2; ps primos com p ∤ (u_p,1, u_p,2).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman Cor. 10.1, Prop. 10.2 e (10.7); a família dos testes vem de H13Criticos (bomR_const).
-/
import H13CotasCelula
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Contagem das células ruins -/

theorem card_le_two_of_adj (T : Finset ℕ) (h : ∀ k ∈ T, ∀ k' ∈ T, k' ≤ k + 1) : T.card ≤ 2 := by
  rcases T.eq_empty_or_nonempty with he | hne
  · rw [he]; simp
  set m := T.min' hne
  have hsub : T ⊆ ({m, m + 1} : Finset ℕ) := by
    intro k hk
    have h1 : m ≤ k := Finset.min'_le T k hk
    have h2 : k ≤ m + 1 := h m (Finset.min'_mem T hne) k hk
    have : k = m ∨ k = m + 1 := by omega
    rcases this with e | e <;> simp [e]
  calc T.card ≤ ({m, m + 1} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      have := Finset.card_insert_le m ({m + 1} : Finset ℕ)
      rw [Finset.card_singleton] at this
      exact this

section B

variable {n : ℕ} (w : Fin (n + 1) → ℤ × ℤ)

open Classical in
/-- **Células perto de τ_j = 1/32**: no máximo duas por `j`. -/
theorem conta_B1 {K : ℕ} (hK : 0 < K) (j : Fin (n + 1)) :
    ((Finset.range K).filter (fun k => loC w K k j < 1 / 32 ∧ 1 / 16 ≤ hiC w K k j)).card ≤ 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set w1 : ℝ := ((w j).1 : ℝ)
  set w2 : ℝ := ((w j).2 : ℝ)
  by_cases hw2 : w2 = 0
  · have : (Finset.range K).filter (fun k => loC w K k j < 1 / 32 ∧ 1 / 16 ≤ hiC w K k j) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro k _ ⟨h1, h2⟩
      have e := hi_sub_lo w hK k j
      have : |((w j).2 : ℝ)| = 0 := by rw [abs_eq_zero]; exact hw2
      rw [this, zero_div] at e
      linarith
    rw [this]; simp
  set rs := (1 / 32 - w1) / w2 with hrs
  refine le_trans (Finset.card_le_card ?_) (celulas_ponto hK rs)
  intro k hk
  obtain ⟨hkK, h1, h2⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hkK, ?_⟩
  set a := (k : ℝ) / K
  set b := ((k : ℝ) + 1) / K
  have hab : a < b := by
    show (k : ℝ) / K < ((k : ℝ) + 1) / K
    exact div_lt_div_of_pos_right (by linarith) hK0
  have ea : tauR a (w j) - 1 / 32 = w2 * (a - rs) := by
    rw [hrs]; unfold tauR; field_simp; ring
  have eb : tauR b (w j) - 1 / 32 = w2 * (b - rs) := by
    rw [hrs]; unfold tauR; field_simp; ring
  have hneg : (tauR a (w j) - 1 / 32) * (tauR b (w j) - 1 / 32) < 0 := by
    unfold loC at h1
    unfold hiC at h2
    rcases le_total (tauR a (w j)) (tauR b (w j)) with hle | hle
    · rw [min_eq_left hle] at h1
      rw [max_eq_right hle] at h2
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · rw [min_eq_right hle] at h1
      rw [max_eq_left hle] at h2
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  rw [ea, eb] at hneg
  have hw22 : 0 < w2 * w2 := mul_self_pos.mpr hw2
  have hprod : (a - rs) * (b - rs) < 0 := by
    have e : w2 * (a - rs) * (w2 * (b - rs)) = (w2 * w2) * ((a - rs) * (b - rs)) := by ring
    rw [e] at hneg
    by_contra hc
    push_neg at hc
    have := mul_nonneg hw22.le hc
    linarith
  constructor
  · by_contra hc
    push_neg at hc
    have : 0 < (a - rs) * (b - rs) := mul_pos (by linarith) (by linarith)
    linarith
  · by_contra hc
    push_neg at hc
    have : 0 < (a - rs) * (b - rs) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith

/-- `|M(r') − M(r)| ≤ 1024` para `r, r' ∈ [0, 1]` com `τ ≥ 1/32` nos dois. -/
theorem mob_janela {w0 wh : ℤ × ℤ} (hd : detZ w0 wh = 1) {r r' : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hr' : r' ∈ Set.Icc (0 : ℝ) 1) (ht : 1 / 32 ≤ tauR r w0) (ht' : 1 / 32 ≤ tauR r' w0) :
    |mobR w0 wh r' - mobR w0 wh r| ≤ 1024 := by
  have h0 : tauR r w0 ≠ 0 := by intro h; rw [h] at ht; norm_num at ht
  have h0' : tauR r' w0 ≠ 0 := by intro h; rw [h] at ht'; norm_num at ht'
  rw [mobR_sub hd h0 h0', abs_div]
  have hpos : 0 < tauR r w0 * tauR r' w0 := mul_pos (by linarith) (by linarith)
  rw [abs_of_pos hpos, div_le_iff₀ hpos]
  have hrr : |r' - r| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
  have hp : 1 / 1024 ≤ tauR r w0 * tauR r' w0 := by nlinarith
  nlinarith

open Classical in
/-- **Células com ponto crítico**: no máximo `2·#critVals` por `j`. -/
theorem conta_B2 {K : ℕ} (hK : 0 < K) (j : Fin (n + 1)) {wh : ℤ × ℤ} (hd : detZ (w j) wh = 1)
    (F : Finset (ℝ × ℝ)) :
    (((Finset.range K).filter (fun k => 1 / 32 ≤ loC w K k j ∧
        ¬ evita F (mobR (w j) wh ((k : ℝ) / K)) (mobR (w j) wh (((k : ℝ) + 1) / K)))).card : ℝ) ≤
      2 * ∑ p ∈ F, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1) := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set S := (Finset.range K).filter (fun k => 1 / 32 ≤ loC w K k j ∧
        ¬ evita F (mobR (w j) wh ((k : ℝ) / K)) (mobR (w j) wh (((k : ℝ) + 1) / K))) with hS
  have hRHS : 0 ≤ ∑ p ∈ F, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1) :=
    Finset.sum_nonneg (fun p _ => by positivity)
  rcases S.eq_empty_or_nonempty with he | ⟨k₀, hk₀⟩
  · rw [he]; simp only [Finset.card_empty, Nat.cast_zero]; linarith
  set M := mobR (w j) wh
  set u := M ((k₀ : ℝ) / K)
  -- pontas das células em [0, 1] e τ ≥ 1/32 nelas
  have pontas : ∀ k ∈ S, ((k : ℝ) / K ∈ Set.Icc (0 : ℝ) 1 ∧ ((k : ℝ) + 1) / K ∈ Set.Icc (0 : ℝ) 1) ∧
      1 / 32 ≤ tauR ((k : ℝ) / K) (w j) ∧ 1 / 32 ≤ tauR (((k : ℝ) + 1) / K) (w j) := by
    intro k hk
    obtain ⟨hkK, h32, _⟩ := Finset.mem_filter.mp hk
    have hkK' : k + 1 ≤ K := Finset.mem_range.mp hkK
    have hkr : ((k : ℝ) + 1) ≤ K := by exact_mod_cast hkK'
    refine ⟨⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩, ?_, ?_⟩
    · rw [div_le_one hK0]; linarith
    · rw [div_le_one hK0]; exact hkr
    · exact le_trans h32 (min_le_left _ _)
    · exact le_trans h32 (min_le_right _ _)
  have hp0 := pontas k₀ hk₀
  -- cada célula de S tem um ponto crítico na janela
  have hsub : S ⊆ (critVals F u 1024).biUnion
      (fun c => S.filter (fun k : ℕ => M ((k : ℝ) / K) ≤ c ∧ c ≤ M (((k : ℝ) + 1) / K))) := by
    intro k hk
    have hk' := hk
    obtain ⟨_, _, hne⟩ := Finset.mem_filter.mp hk'
    obtain ⟨⟨ha01, hb01⟩, hta, htb⟩ := pontas k hk
    unfold evita at hne
    push_neg at hne
    obtain ⟨p, hp, hq, k', hk'⟩ := hne
    have hwin : ∀ c, M ((k : ℝ) / K) ≤ c → c ≤ M (((k : ℝ) + 1) / K) → |c - u| ≤ 1024 := by
      intro c hc1 hc2
      have w1 := mob_janela hd hp0.1.1 ha01 hp0.2.1 hta
      have w2 := mob_janela hd hp0.1.1 hb01 hp0.2.1 htb
      rw [abs_le] at w1 w2 ⊢
      constructor <;> linarith [w1.1, w1.2, w2.1, w2.2]
    by_cases h1 : ((k' : ℝ) + p.2) / p.1 ∈ Set.Icc (M ((k : ℝ) / K)) (M (((k : ℝ) + 1) / K))
    · refine Finset.mem_biUnion.mpr ⟨((k' : ℝ) + p.2) / p.1, ?_, Finset.mem_filter.mpr ⟨hk, h1⟩⟩
      exact mem_critVals hp hq (Or.inl rfl) (hwin _ h1.1 h1.2)
    · have h2 := hk' h1
      have e : ((k' : ℝ) - p.2) / p.1 = ((k' : ℝ) + -p.2) / p.1 := by ring
      rw [e] at h2
      refine Finset.mem_biUnion.mpr ⟨((k' : ℝ) + -p.2) / p.1, ?_, Finset.mem_filter.mpr ⟨hk, h2⟩⟩
      exact mem_critVals hp hq (Or.inr rfl) (hwin _ h2.1 h2.2)
  -- cada ponto crítico está em no máximo duas células de S
  have hfib : ∀ c : ℝ, (S.filter (fun k : ℕ => M ((k : ℝ) / K) ≤ c ∧ c ≤ M (((k : ℝ) + 1) / K))).card ≤ 2 := by
    intro c
    apply card_le_two_of_adj
    intro k hk k' hk'
    obtain ⟨hkS, _, hc2⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkS', hc1', _⟩ := Finset.mem_filter.mp hk'
    by_contra hlt
    push_neg at hlt
    obtain ⟨_, _, htb⟩ := pontas k hkS
    obtain ⟨_, hta', _⟩ := pontas k' hkS'
    have hlt' : ((k : ℝ) + 1) / K < (k' : ℝ) / K := by
      apply div_lt_div_of_pos_right _ hK0
      have : k + 1 < k' := by omega
      exact_mod_cast this
    have h0 : tauR (((k : ℝ) + 1) / K) (w j) ≠ 0 := by intro h; rw [h] at htb; norm_num at htb
    have h0' : tauR ((k' : ℝ) / K) (w j) ≠ 0 := by intro h; rw [h] at hta'; norm_num at hta'
    have hdiff := mobR_sub hd h0 h0'
    have hpos : 0 < ((k' : ℝ) / K - ((k : ℝ) + 1) / K) /
        (tauR (((k : ℝ) + 1) / K) (w j) * tauR ((k' : ℝ) / K) (w j)) :=
      div_pos (by linarith) (mul_pos (by linarith) (by linarith))
    have : M ((k' : ℝ) / K) - M (((k : ℝ) + 1) / K) > 0 := by
      show mobR (w j) wh ((k' : ℝ) / K) - mobR (w j) wh (((k : ℝ) + 1) / K) > 0
      rw [hdiff]; exact hpos
    linarith
  calc (S.card : ℝ) ≤ (((critVals F u 1024).biUnion
        (fun c => S.filter (fun k : ℕ => M ((k : ℝ) / K) ≤ c ∧ c ≤ M (((k : ℝ) + 1) / K)))).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ c ∈ critVals F u 1024, ((S.filter (fun k : ℕ => M ((k : ℝ) / K) ≤ c ∧
          c ≤ M (((k : ℝ) + 1) / K))).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ c ∈ critVals F u 1024, (2 : ℝ) := Finset.sum_le_sum (fun c _ => by exact_mod_cast hfib c)
    _ = 2 * ((critVals F u 1024).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 2 * ∑ p ∈ F, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1) := by
        have := card_critVals F u (ℓ := 1024) (by norm_num)
        linarith

end B

/-! ## 2. A média de um passeio relativo sobre as bases -/

/-- O número de células ruins admitido: `Σ_j (2 + 2·Σ_{(q,δ)} 2(2|q|·1024 + 2|δ| + 1))`. -/
noncomputable def nRuins {n : ℕ} (Fam : Fin (n + 1) → Finset (ℝ × ℝ)) : ℝ :=
  ∑ j, (2 + 2 * ∑ p ∈ Fam j, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1))

open Classical in
/-- **A média de um passeio relativo sobre as bases** (Lichtman Prop. 10.2, um passeio): com as
condições de caixa `fbox` dos vetores `G(v)w_j` e os testes `B_j` em `M_j(r_v)` (constantes entre os
pontos críticos da família `Fam j`),
`|#(Q ∧ div) − π·#Q| ≤ K·(12E + 120π·A·B₀·larg·(6/π²)/K) + nRuins·(30π·A·B₀·(6/π²)/K + 2E)`. -/
theorem media_passeio {C θ : ℝ} (hC : Cor101 C θ) (hC0 : 0 ≤ C) {A B₀ : ℝ} (hA : 2 ≤ A)
    (hB : 2 ≤ B₀) {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) {u : ℕ → ℤ × ℤ}
    (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2))
    {n : ℕ} {w wh : Fin (n + 1) → ℤ × ℤ} (hw0 : w 0 = (1, 0)) (hd : ∀ j, detZ (w j) (wh j) = 1)
    {W : ℝ} (hW : ∀ j, |((w j).2 : ℝ)| ≤ W)
    (Bj : Fin (n + 1) → ℝ → Prop) (Fam : Fin (n + 1) → Finset (ℝ × ℝ))
    (hBj : ∀ j α β ρ ρ', ρ ∈ Set.Icc α β → ρ' ∈ Set.Icc α β → evita (Fam j) α β →
      (Bj j ρ ↔ Bj j ρ'))
    {K : ℕ} (hK : 0 < K) :
    |discr A B₀ ps u (∏ p ∈ ps, (1 / ((p : ℝ) + 1)))
        (fun v => fbox w A B₀ v ∧ ∀ j, Bj j (mobR (w j) (wh j) (rV v)))| ≤
      K * (12 * errC C θ A B₀ ps +
        120 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * larg W A B₀ K * (6 / Real.pi ^ 2) / K) +
      nRuins Fam * (30 * (∏ p ∈ ps, (1 / ((p : ℝ) + 1))) * A * B₀ * (6 / Real.pi ^ 2) / K +
        2 * errC C θ A B₀ ps) := by
  have hA0 : (0 : ℝ) < A := by linarith
  have hB0 : (0 : ℝ) < B₀ := by linarith
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  have hE := errC_nonneg (θ := θ) hC0 hA0 hB0 ps
  have hπ0 := piP_nonneg ps
  have hW0 : 0 ≤ W := le_trans (abs_nonneg _) (hW 0)
  have hlarg0 : 0 ≤ larg W A B₀ K := by unfold larg; positivity
  set π := ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) with hπdef
  set Fb : ℕ × ℕ → Prop := fun v => ∀ j, Bj j (mobR (w j) (wh j) (rV v)) with hFbdef
  set gb := 12 * errC C θ A B₀ ps + 120 * π * A * B₀ * larg W A B₀ K * (6 / Real.pi ^ 2) / K
    with hgbdef
  set bb := 30 * π * A * B₀ * (6 / Real.pi ^ 2) / K + 2 * errC C θ A B₀ ps with hbbdef
  have hgb : 0 ≤ gb := by
    have : 0 ≤ 120 * π * A * B₀ * larg W A B₀ K * (6 / Real.pi ^ 2) / K := by positivity
    linarith
  have hbb : 0 ≤ bb := by
    have : 0 ≤ 30 * π * A * B₀ * (6 / Real.pi ^ 2) / K := by positivity
    linarith
  set M : Fin (n + 1) → ℝ → ℝ := fun j => mobR (w j) (wh j) with hMdef
  set Good : ℕ → Prop := fun k => (∀ j, 1 / 32 ≤ loC w K k j) ∧
    (∀ j, evita (Fam j) (M j ((k : ℝ) / K)) (M j (((k : ℝ) + 1) / K))) with hGood
  set Zc : ℕ → Prop := fun k => ∃ j, hiC w K k j < 1 / 16 with hZc
  rw [discr_celulas ps u π (fun v => fbox w A B₀ v ∧ Fb v) hK]
  -- cota por célula
  have hper : ∀ k ∈ Finset.range K,
      |discr A B₀ ps u π (fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k)| ≤
        gb + (if ¬ Good k ∧ ¬ Zc k then bb else 0) := by
    intro k hkK
    have hk : k < K := Finset.mem_range.mp hkK
    by_cases hg : Good k
    · obtain ⟨h32, hev⟩ := hg
      have hcb := celula_boa hC hC0 hA hB hps hu hw0 hK hk h32 hW Fb
        (∀ j, Bj j (M j ((k : ℝ) / K))) (by
          intro v _ hc
          obtain ⟨c1, c2⟩ := (celula_iff hK v k).mp hc
          have hsimp : ∀ j, (Bj j (M j (rV v)) ↔ Bj j (M j ((k : ℝ) / K))) := by
            intro j
            have hta : 1 / 32 ≤ tauR ((k : ℝ) / K) (w j) := le_trans (h32 j) (min_le_left _ _)
            have htb : 1 / 32 ≤ tauR (((k : ℝ) + 1) / K) (w j) :=
              le_trans (h32 j) (min_le_right _ _)
            have htr : 1 / 32 ≤ tauR (rV v) (w j) :=
              le_trans (h32 j) (tau_entre w hK c1 c2.le j).1
            have ne : ∀ r, 1 / 32 ≤ tauR r (w j) → tauR r (w j) ≠ 0 := by
              intro r hr h0; rw [h0] at hr; norm_num at hr
            have m1 : M j ((k : ℝ) / K) ≤ M j (rV v) := by
              have e := mobR_sub (hd j) (ne _ hta) (ne _ htr)
              have : 0 ≤ (rV v - (k : ℝ) / K) / (tauR ((k : ℝ) / K) (w j) * tauR (rV v) (w j)) :=
                div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
              show mobR (w j) (wh j) ((k : ℝ) / K) ≤ mobR (w j) (wh j) (rV v)
              linarith
            have m2 : M j (rV v) ≤ M j (((k : ℝ) + 1) / K) := by
              have e := mobR_sub (hd j) (ne _ htr) (ne _ htb)
              have : 0 ≤ (((k : ℝ) + 1) / K - rV v) /
                  (tauR (rV v) (w j) * tauR (((k : ℝ) + 1) / K) (w j)) :=
                div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
              show mobR (w j) (wh j) (rV v) ≤ mobR (w j) (wh j) (((k : ℝ) + 1) / K)
              linarith
            exact hBj j _ _ _ _ ⟨m1, m2⟩ ⟨le_rfl, le_trans m1 m2⟩ (hev j)
          constructor
          · intro h j; exact (hsimp j).mp (h j)
          · intro h j; exact (hsimp j).mpr (h j))
      have : (0 : ℝ) ≤ (if ¬ Good k ∧ ¬ Zc k then bb else 0) := by split_ifs <;> linarith
      linarith
    · by_cases hz : Zc k
      · obtain ⟨j, hj⟩ := hz
        rw [celula_Z hw0 hA0 hK hj ps u π Fb, abs_zero]
        have : (0 : ℝ) ≤ (if ¬ Good k ∧ ¬ Zc k then bb else 0) := by split_ifs <;> linarith
        linarith
      · rw [if_pos ⟨hg, hz⟩]
        have := celula_ruim hC hC0 hA hB hps hu hw0 hK hk Fb
        linarith
  -- as células ruins
  set Bad := (Finset.range K).filter (fun k => ¬ Good k ∧ ¬ Zc k) with hBad
  have hBadc : (Bad.card : ℝ) ≤ nRuins Fam := by
    set B1 : Fin (n + 1) → Finset ℕ := fun j =>
      (Finset.range K).filter (fun k => loC w K k j < 1 / 32 ∧ 1 / 16 ≤ hiC w K k j)
    set B2 : Fin (n + 1) → Finset ℕ := fun j =>
      (Finset.range K).filter (fun k => 1 / 32 ≤ loC w K k j ∧
        ¬ evita (Fam j) (mobR (w j) (wh j) ((k : ℝ) / K)) (mobR (w j) (wh j) (((k : ℝ) + 1) / K)))
    have hsub : Bad ⊆ (Finset.univ.biUnion B1) ∪ (Finset.univ.biUnion B2) := by
      intro k hk
      obtain ⟨hkK, hng, hnz⟩ := Finset.mem_filter.mp hk
      have hhi : ∀ j, 1 / 16 ≤ hiC w K k j := by
        intro j; by_contra h; push_neg at h; exact hnz ⟨j, h⟩
      by_cases hreg : ∀ j, 1 / 32 ≤ loC w K k j
      · have : ¬ ∀ j, evita (Fam j) (M j ((k : ℝ) / K)) (M j (((k : ℝ) + 1) / K)) :=
          fun h => hng ⟨hreg, h⟩
        push_neg at this
        obtain ⟨j, hj⟩ := this
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hkK, hreg j, hj⟩⟩)
      · push_neg at hreg
        obtain ⟨j, hj⟩ := hreg
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _,
          Finset.mem_filter.mpr ⟨hkK, hj, hhi j⟩⟩)
    have c1 : ((Finset.univ.biUnion B1).card : ℝ) ≤ ∑ j : Fin (n + 1), (2 : ℝ) := by
      calc ((Finset.univ.biUnion B1).card : ℝ) ≤ ∑ j : Fin (n + 1), ((B1 j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ j : Fin (n + 1), (2 : ℝ) := Finset.sum_le_sum (fun j _ => by
            exact_mod_cast conta_B1 w hK j)
    have c2 : ((Finset.univ.biUnion B2).card : ℝ) ≤
        ∑ j, 2 * ∑ p ∈ Fam j, 2 * (2 * |p.1| * 1024 + 2 * |p.2| + 1) := by
      calc ((Finset.univ.biUnion B2).card : ℝ) ≤ ∑ j : Fin (n + 1), ((B2 j).card : ℝ) := by
            exact_mod_cast Finset.card_biUnion_le
        _ ≤ _ := Finset.sum_le_sum (fun j _ => conta_B2 w hK j (hd j) (Fam j))
    have c0 : (Bad.card : ℝ) ≤ ((Finset.univ.biUnion B1).card : ℝ) +
        ((Finset.univ.biUnion B2).card : ℝ) := by
      have := le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
      exact_mod_cast this
    unfold nRuins
    rw [Finset.sum_add_distrib]
    linarith
  calc |∑ k ∈ Finset.range K, discr A B₀ ps u π (fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k)|
      ≤ ∑ k ∈ Finset.range K,
          |discr A B₀ ps u π (fun v => (fbox w A B₀ v ∧ Fb v) ∧ celula K v = k)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range K, (gb + (if ¬ Good k ∧ ¬ Zc k then bb else 0)) :=
        Finset.sum_le_sum hper
    _ = K * gb + (Bad.card : ℝ) * bb := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ K * gb + nRuins Fam * bb := by
        have := mul_le_mul_of_nonneg_right hBadc hbb
        linarith

end H1Lichtman

#print axioms H1Lichtman.conta_B1
#print axioms H1Lichtman.conta_B2
#print axioms H1Lichtman.media_passeio
