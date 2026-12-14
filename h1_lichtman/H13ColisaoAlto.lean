/-
# O posto de colisão, parte 3: os termos de posto alto pela iteração absoluta   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Para uma floresta φ de restrições
  (cada endereço aponta para um anterior), a soma absoluta Σ_{histórias} peso·termoF(igualdades)φ, com
  pesos ≥ 0, é ≤ G₀·R^N·Δ^{posto φ}·Γ: cada restrição prescreve o valor de um nascimento posterior, que
  custa um átomo Δ (preprint da OpenAI (4.47)–(4.50)). Prova por indução, tirando a última aresta.

DEFINIÇÕES
  indIgR val a b = [igual val a b] (em ℝ).
  restringe op N φ = φ só nos endereços com op ≤ N.
  qPiv … a       = o valor do pivô de a na história curta (0 se não houver).

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `valH_snoc`, `valH_snoc_ultima`, `valH_grande` : os valores da história com uma aresta a mais.
  * `posto_split` : posto φ = posto(restrita) + #{op = N+1} + #{op > N+1}.
  * `termoF_split` : termoF da história longa ≤ termoF(restrita) da curta·[nada além de N+1]·
        ∏_{op a = N+1} [valor de a = valor do pivô].
  * `soma_snoc` : reindexação das histórias pela última aresta (`Fin.snocEquiv`).
  * `cota_posto_alto` : com pesos g₀, K_e, g_N ≥ 0, g_N ≤ Γ (Γ ≥ 0), Σ_s g₀(s) ≤ G₀, op monótona nos
    endereços, endereços distintos da mesma operação nunca iguais, e a cota de linha com valores
    prescritos Σ_{s', c} K_e(s, c, s')·∏_{a∈A}[valor de a = q_a] ≤ R·Δ^{|A|} (A ⊆ endereços da aresta e):
        Σ_{histórias} g₀·∏K·g_N·termoF(indIgR)φ ≤ G₀·R^N·Δ^{posto φ}·Γ.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H13ColisaoBaixo
import Mathlib.Tactic

open Finset

namespace H1Lichtman

variable {σ Ch : Type*} [Fintype σ] [Fintype Ch]

/-- `[igual val a b]` em ℝ. -/
noncomputable def indIgR {n : ℕ} (val : Fin n → Option ℕ) (a b : Fin n) : ℝ :=
  if igual val a b then 1 else 0

theorem indIgR_nonneg {n : ℕ} (val : Fin n → Option ℕ) (a b : Fin n) : 0 ≤ indIgR val a b := by
  unfold indIgR; split_ifs <;> norm_num

theorem fatorF_indIgR_nonneg {n : ℕ} (val : Fin n → Option ℕ) (a : Fin n) (o : Option (Fin n)) :
    0 ≤ fatorF (indIgR val) a o := by
  cases o with
  | none => simp [fatorF]
  | some b => exact indIgR_nonneg val a b

theorem termoF_indIgR_nonneg {n : ℕ} (val : Fin n → Option ℕ) (φ : Fin n → Option (Fin n)) :
    0 ≤ termoF (indIgR val) φ :=
  Finset.prod_nonneg (fun a _ => fatorF_indIgR_nonneg val a (φ a))

/-! ## 1. Valores numa história com uma aresta a mais -/

theorem valH_snoc {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f' : Fin (N + 1) → σ) (s' : σ) (g' : Fin N → Ch)
    (c : Ch) (a : Fin n) (ha : op a ≤ N) :
    valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ) (Fin.snoc g' c : Fin (N + 1) → Ch) a
      = valH op vI vA f' g' a := by
  unfold valH
  by_cases h0 : op a = 0
  · rw [dif_pos h0, dif_pos h0]
    have : (0 : Fin (N + 2)) = Fin.castSucc (0 : Fin (N + 1)) := rfl
    rw [this, Fin.snoc_castSucc]
  · rw [dif_neg h0, dif_neg h0, dif_pos (by omega : op a ≤ N + 1), dif_pos ha]
    have e1 : (⟨op a - 1, by omega⟩ : Fin (N + 2)) = Fin.castSucc ⟨op a - 1, by omega⟩ := rfl
    have e2 : (⟨op a - 1, by omega⟩ : Fin (N + 1)) = Fin.castSucc ⟨op a - 1, by omega⟩ := rfl
    have e3 : (⟨op a, by omega⟩ : Fin (N + 2)) = Fin.castSucc ⟨op a, by omega⟩ := rfl
    rw [e1, e2, e3, Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]

theorem valH_snoc_ultima {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f' : Fin (N + 1) → σ) (s' : σ) (g' : Fin N → Ch)
    (c : Ch) (a : Fin n) (ha : op a = N + 1) :
    valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ) (Fin.snoc g' c : Fin (N + 1) → Ch) a
      = vA a (f' (Fin.last N)) c s' := by
  unfold valH
  rw [dif_neg (by omega : op a ≠ 0), dif_pos (by omega : op a ≤ N + 1)]
  have e1 : (⟨op a - 1, by omega⟩ : Fin (N + 2)) = Fin.castSucc (Fin.last N) := by
    ext; simp; omega
  have e2 : (⟨op a - 1, by omega⟩ : Fin (N + 1)) = Fin.last N := by ext; simp; omega
  have e3 : (⟨op a, by omega⟩ : Fin (N + 2)) = Fin.last (N + 1) := by ext; simp; omega
  rw [e1, e2, e3, Fin.snoc_castSucc, Fin.snoc_last, Fin.snoc_last]

theorem valH_grande {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch) (a : Fin n)
    (ha : N < op a) : valH op vI vA f g a = none := by
  unfold valH
  rw [dif_neg (by omega : op a ≠ 0), dif_neg (by omega : ¬ op a ≤ N)]

/-! ## 2. A floresta restrita e o posto -/

/-- A floresta restrita às operações `≤ N`. -/
def restringe {n : ℕ} (op : Fin n → ℕ) (N : ℕ) (φ : Fin n → Option (Fin n)) :
    Fin n → Option (Fin n) :=
  fun a => if op a ≤ N then φ a else none

/-- O valor do pivô de `a` na história curta (0 se não houver). -/
noncomputable def qPiv {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (φ : Fin n → Option (Fin n)) (f' : Fin (N + 1) → σ)
    (g' : Fin N → Ch) (a : Fin n) : ℕ :=
  match φ a with
  | none => 0
  | some b => (valH op vI vA f' g' b).getD 0

theorem posto_split {n : ℕ} (op : Fin n → ℕ) (N : ℕ) (φ : Fin n → Option (Fin n)) :
    posto φ = posto (restringe op N φ) +
      (Finset.univ.filter (fun a => op a = N + 1 ∧ φ a ≠ none)).card +
      (Finset.univ.filter (fun a => N + 1 < op a ∧ φ a ≠ none)).card := by
  unfold posto restringe
  have h1 : (Finset.univ.filter (fun a : Fin n => φ a ≠ none)) =
      (Finset.univ.filter (fun a : Fin n => (if op a ≤ N then φ a else none) ≠ none)) ∪
      ((Finset.univ.filter (fun a => op a = N + 1 ∧ φ a ≠ none)) ∪
        (Finset.univ.filter (fun a => N + 1 < op a ∧ φ a ≠ none))) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases ha : op a ≤ N
    · simp only [ha, ↓reduceIte]
      constructor
      · intro h; exact Or.inl h
      · rintro (h | ⟨_, h⟩ | ⟨_, h⟩) <;> exact h
    · simp only [ha, ↓reduceIte, ne_eq, not_true_eq_false, false_or]
      constructor
      · intro h
        by_cases h2 : op a = N + 1
        · exact Or.inl ⟨h2, h⟩
        · exact Or.inr ⟨by omega, h⟩
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
  rw [h1, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, add_assoc]
  · rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  · rw [Finset.disjoint_left]
    intro a h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at h1 h2
    by_cases ha : op a ≤ N
    · rcases h2 with ⟨h3, _⟩ | ⟨h3, _⟩ <;> omega
    · simp [ha] at h1

/-! ## 3. A separação de `termoF` -/

theorem indIgR_congr {n : ℕ} {val val' : Fin n → Option ℕ} {a b : Fin n}
    (ha : val a = val' a) (hb : val b = val' b) : indIgR val a b = indIgR val' a b := by
  have h : igual val a b ↔ igual val' a b := by
    unfold igual; rw [ha, hb]
  unfold indIgR
  by_cases h1 : igual val a b
  · rw [if_pos h1, if_pos (h.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h.mpr h2))]

theorem fator_baixo {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (φ : Fin n → Option (Fin n))
    (hpiv : ∀ a b, φ a = some b → b < a) (hmono : ∀ a b : Fin n, b < a → op b ≤ op a)
    (f' : Fin (N + 1) → σ) (s' : σ) (g' : Fin N → Ch) (c : Ch) (a : Fin n) (ha : op a ≤ N) :
    fatorF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
        (Fin.snoc g' c : Fin (N + 1) → Ch))) a (φ a)
      = fatorF (indIgR (valH op vI vA f' g')) a (restringe op N φ a) := by
  unfold restringe
  rw [if_pos ha]
  cases hφa : φ a with
  | none => rfl
  | some b =>
    have hb : op b ≤ N := (hmono a b (hpiv a b hφa)).trans ha
    simp only [fatorF]
    exact indIgR_congr (valH_snoc op vI vA f' s' g' c a ha) (valH_snoc op vI vA f' s' g' c b hb)

theorem fator_alto {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (φ : Fin n → Option (Fin n))
    (hpiv : ∀ a b, φ a = some b → b < a) (hmono : ∀ a b : Fin n, b < a → op b ≤ op a)
    (hdA : ∀ a b : Fin n, a ≠ b → op a = op b → 0 < op a →
      ∀ s c s' p, vA a s c s' = some p → vA b s c s' ≠ some p)
    (f' : Fin (N + 1) → σ) (s' : σ) (g' : Fin N → Ch) (c : Ch) (a : Fin n) (ha : N < op a) :
    fatorF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
        (Fin.snoc g' c : Fin (N + 1) → Ch))) a (φ a)
      ≤ (if φ a = none then 1 else if op a = N + 1 then
          (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a) then 1 else 0) else 0) := by
  cases hφa : φ a with
  | none => simp [fatorF]
  | some b =>
    have hba := hpiv a b hφa
    have hb := hmono a b hba
    simp only [fatorF, reduceCtorEq, ↓reduceIte]
    set val := valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ) (Fin.snoc g' c : Fin (N + 1) → Ch)
      with hval
    by_cases hig : igual val a b
    · obtain ⟨p, hp1, hp2⟩ := hig
      have hle : indIgR val a b ≤ 1 := by unfold indIgR; split_ifs <;> norm_num
      by_cases h1 : op a = N + 1
      · rw [if_pos h1]
        rw [hval, valH_snoc_ultima op vI vA f' s' g' c a h1] at hp1
        by_cases hbN : op b ≤ N
        · rw [hval, valH_snoc op vI vA f' s' g' c b hbN] at hp2
          have hq : qPiv op vI vA φ f' g' a = p := by
            unfold qPiv; rw [hφa]; simp only [hp2, Option.getD_some]
          rw [hq, if_pos hp1]
          exact hle
        · exfalso
          rw [hval, valH_snoc_ultima op vI vA f' s' g' c b (by omega)] at hp2
          exact hdA a b (ne_of_gt hba) (by omega) (by omega) _ _ _ p hp1 hp2
      · exfalso
        rw [hval, valH_grande op vI vA _ _ a (by omega)] at hp1
        simp at hp1
    · have h0 : indIgR val a b = 0 := by unfold indIgR; rw [if_neg hig]
      rw [h0]
      split_ifs <;> norm_num

open Classical in
/-- **Separação de `termoF`**. -/
theorem termoF_split {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (φ : Fin n → Option (Fin n))
    (hpiv : ∀ a b, φ a = some b → b < a) (hmono : ∀ a b : Fin n, b < a → op b ≤ op a)
    (hdA : ∀ a b : Fin n, a ≠ b → op a = op b → 0 < op a →
      ∀ s c s' p, vA a s c s' = some p → vA b s c s' ≠ some p)
    (f' : Fin (N + 1) → σ) (s' : σ) (g' : Fin N → Ch) (c : Ch) :
    termoF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
        (Fin.snoc g' c : Fin (N + 1) → Ch))) φ
      ≤ termoF (indIgR (valH op vI vA f' g')) (restringe op N φ) *
        ((if Finset.univ.filter (fun a => N + 1 < op a ∧ φ a ≠ none) = ∅ then 1 else 0) *
          ∏ a ∈ Finset.univ.filter (fun a => op a = N + 1 ∧ φ a ≠ none),
            (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a) then (1 : ℝ) else 0)) := by
  unfold termoF
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun a => op a ≤ N),
    ← Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin n)) (fun a => op a ≤ N)
      (f := fun a => fatorF (indIgR (valH op vI vA f' g')) a (restringe op N φ a))]
  have hbaixo : ∏ a ∈ Finset.univ.filter (fun a => op a ≤ N),
      fatorF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
        (Fin.snoc g' c : Fin (N + 1) → Ch))) a (φ a)
      = ∏ a ∈ Finset.univ.filter (fun a => op a ≤ N),
          fatorF (indIgR (valH op vI vA f' g')) a (restringe op N φ a) :=
    Finset.prod_congr rfl (fun a ha => fator_baixo op vI vA φ hpiv hmono f' s' g' c a
      (Finset.mem_filter.mp ha).2)
  have hum : ∏ a ∈ Finset.univ.filter (fun a => ¬ op a ≤ N),
      fatorF (indIgR (valH op vI vA f' g')) a (restringe op N φ a) = 1 := by
    refine Finset.prod_eq_one (fun a ha => ?_)
    have := (Finset.mem_filter.mp ha).2
    simp [restringe, this, fatorF]
  rw [hbaixo, hum, mul_one]
  apply mul_le_mul_of_nonneg_left _ (Finset.prod_nonneg (fun a _ => fatorF_indIgR_nonneg _ _ _))
  -- o produto alto
  calc ∏ a ∈ Finset.univ.filter (fun a => ¬ op a ≤ N),
        fatorF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
          (Fin.snoc g' c : Fin (N + 1) → Ch))) a (φ a)
      ≤ ∏ a ∈ Finset.univ.filter (fun a => ¬ op a ≤ N),
          (if φ a = none then (1 : ℝ) else if op a = N + 1 then
            (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a) then 1 else 0) else 0) := by
        apply Finset.prod_le_prod₀
        · intro a _; exact fatorF_indIgR_nonneg _ _ _
        · intro a ha
          exact fator_alto op vI vA φ hpiv hmono hdA f' s' g' c a
            (by have := (Finset.mem_filter.mp ha).2; omega)
    _ = (if Finset.univ.filter (fun a => N + 1 < op a ∧ φ a ≠ none) = ∅ then 1 else 0) *
          ∏ a ∈ Finset.univ.filter (fun a => op a = N + 1 ∧ φ a ≠ none),
            (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a) then (1 : ℝ) else 0) := by
        split_ifs with hB
        · rw [one_mul]
          rw [← Finset.prod_filter_mul_prod_filter_not
            (Finset.univ.filter (fun a => ¬ op a ≤ N)) (fun a => φ a = none)]
          have h1 : ∏ a ∈ (Finset.univ.filter (fun a => ¬ op a ≤ N)).filter (fun a => φ a = none),
              (if φ a = none then (1 : ℝ) else if op a = N + 1 then
                (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a) then 1 else 0)
                else 0) = 1 := by
            refine Finset.prod_eq_one (fun a ha => ?_)
            rw [if_pos (Finset.mem_filter.mp ha).2]
          rw [h1, one_mul]
          apply Finset.prod_congr
          · ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨h2, h3⟩
              refine ⟨?_, h3⟩
              by_contra h4
              have : a ∈ Finset.univ.filter (fun a => N + 1 < op a ∧ φ a ≠ none) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨by omega, h3⟩
              rw [hB] at this
              exact absurd this (Finset.notMem_empty a)
            · rintro ⟨h2, h3⟩
              exact ⟨by omega, h3⟩
          · intro a ha
            have := (Finset.mem_filter.mp ha).2
            rw [if_neg this.2, if_pos this.1]
        · rw [zero_mul]
          obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hB
          have ha' := (Finset.mem_filter.mp ha).2
          apply Finset.prod_eq_zero (i := a)
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · rw [if_neg ha'.2, if_neg (by omega)]


/-! ## 4. Reindexação pela última aresta -/

theorem soma_snoc {N : ℕ} (F : (Fin (N + 2) → σ) → (Fin (N + 1) → Ch) → ℝ) :
    ∑ f : Fin (N + 2) → σ, ∑ g : Fin (N + 1) → Ch, F f g
      = ∑ f' : Fin (N + 1) → σ, ∑ g' : Fin N → Ch, ∑ s' : σ, ∑ c : Ch,
          F (Fin.snoc f' s') (Fin.snoc g' c) := by
  rw [← (Fin.snocEquiv (fun _ : Fin (N + 2) => σ)).sum_comp]
  simp only [Fin.snocEquiv_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun f' _ => ?_)
  have h : ∀ s' : σ, ∑ g : Fin (N + 1) → Ch, F (Fin.snoc f' s') g
      = ∑ g' : Fin N → Ch, ∑ c : Ch, F (Fin.snoc f' s') (Fin.snoc g' c) := by
    intro s'
    rw [← (Fin.snocEquiv (fun _ : Fin (N + 1) => Ch)).sum_comp]
    simp only [Fin.snocEquiv_apply]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_comm]

/-! ## 5. A cota absoluta -/

/-- **Cota de posto alto**. -/
theorem cota_posto_alto : ∀ (N : ℕ) {n : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (φ : Fin n → Option (Fin n)),
    (∀ a b, φ a = some b → b < a) →
    (∀ a b : Fin n, b < a → op b ≤ op a) →
    (∀ a b : Fin n, a ≠ b → op a = 0 → op b = 0 → ∀ s p, vI a s = some p → vI b s ≠ some p) →
    (∀ a b : Fin n, a ≠ b → op a = op b → 0 < op a →
      ∀ s c s' p, vA a s c s' = some p → vA b s c s' ≠ some p) →
    ∀ (g0 : σ → ℝ), (∀ s, 0 ≤ g0 s) → ∀ (K : Fin N → σ → Ch → σ → ℝ),
    (∀ e s c s', 0 ≤ K e s c s') → ∀ (gN : σ → ℝ), (∀ s, 0 ≤ gN s) → ∀ {Γ G0 Rr Δ : ℝ},
    0 ≤ Γ → (∀ s, gN s ≤ Γ) → ∑ s : σ, g0 s ≤ G0 → 0 ≤ Δ → 0 ≤ Rr →
    (∀ (e : Fin N) (s : σ) (A : Finset (Fin n)) (q : Fin n → ℕ), (∀ a ∈ A, op a = (e : ℕ) + 1) →
      ∑ s' : σ, ∑ c : Ch, K e s c s' * ∏ a ∈ A, (if vA a s c s' = some (q a) then (1 : ℝ) else 0)
        ≤ Rr * Δ ^ A.card) →
    ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
      g0 (f 0) * (∏ e : Fin N, K e (f e.castSucc) (g e) (f e.succ)) * gN (f (Fin.last N)) *
        termoF (indIgR (valH op vI vA f g)) φ
      ≤ G0 * Rr ^ N * Δ ^ posto φ * Γ
  | 0, n, op, vI, vA, φ, hpiv, hmono, hdI, _, g0, hg0, K, _, gN, hgN0, Γ, G0, Rr, Δ, hΓ, hgN,
      hG0, hΔ, _, _ => by
    have hG00 : 0 ≤ G0 := (Finset.sum_nonneg (fun s _ => hg0 s)).trans hG0
    by_cases hp : posto φ = 0
    · have hφn : ∀ a, φ a = none := by
        intro a
        by_contra h
        have hm : a ∈ Finset.univ.filter (fun a => φ a ≠ none) := by simp [h]
        unfold posto at hp
        rw [Finset.card_eq_zero] at hp
        rw [hp] at hm
        exact absurd hm (Finset.notMem_empty a)
      have hT : ∀ (f : Fin 1 → σ) (g : Fin 0 → Ch), termoF (indIgR (valH op vI vA f g)) φ = 1 := by
        intro f g
        unfold termoF
        refine Finset.prod_eq_one (fun a _ => ?_)
        rw [hφn a]; rfl
      simp only [hT, mul_one, hp, pow_zero, Finset.univ_eq_empty, Finset.prod_empty,
        Finset.univ_unique, Finset.sum_singleton]
      rw [← (Equiv.funUnique (Fin 1) σ).symm.sum_comp]
      calc ∑ s : σ, g0 ((Equiv.funUnique (Fin 1) σ).symm s 0) *
            gN ((Equiv.funUnique (Fin 1) σ).symm s (Fin.last 0))
          ≤ ∑ s : σ, g0 s * Γ := by
            refine Finset.sum_le_sum (fun s _ => ?_)
            simp only [Equiv.funUnique_symm_apply]
            exact mul_le_mul_of_nonneg_left (hgN _) (hg0 s)
        _ = (∑ s : σ, g0 s) * Γ := by rw [Finset.sum_mul]
        _ ≤ G0 * Γ := mul_le_mul_of_nonneg_right hG0 hΓ
    · have hT : ∀ (f : Fin 1 → σ) (g : Fin 0 → Ch), termoF (indIgR (valH op vI vA f g)) φ = 0 := by
        intro f g
        obtain ⟨a, ha⟩ : ∃ a, φ a ≠ none := by
          by_contra h
          push Not at h
          apply hp
          unfold posto
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro a _; exact not_not.mpr (h a)
        cases hφa : φ a with
        | none => exact absurd hφa ha
        | some b =>
          unfold termoF
          apply Finset.prod_eq_zero (Finset.mem_univ a)
          rw [hφa]
          show indIgR _ a b = 0
          unfold indIgR
          rw [if_neg]
          rintro ⟨p, hp1, hp2⟩
          by_cases h0 : op a = 0
          · have hb0 : op b = 0 := by have := hmono a b (hpiv a b hφa); omega
            rw [valH_ini op vI vA f g a h0] at hp1
            rw [valH_ini op vI vA f g b hb0] at hp2
            exact hdI a b (ne_of_gt (hpiv a b hφa)) h0 hb0 _ p hp1 hp2
          · rw [valH_grande op vI vA f g a (by omega)] at hp1
            simp at hp1
      simp only [hT, mul_zero, Finset.sum_const_zero]
      positivity
  | N + 1, n, op, vI, vA, φ, hpiv, hmono, hdI, hdA, g0, hg0, K, hK, gN, hgN0, Γ, G0, Rr, Δ, hΓ,
      hgN, hG0, hΔ, hR, hAr => by
    classical
    set C := Finset.univ.filter (fun a => op a = N + 1 ∧ φ a ≠ none) with hC
    set Bg := Finset.univ.filter (fun a => N + 1 < op a ∧ φ a ≠ none) with hBg
    have hpiv' : ∀ a b, restringe op N φ a = some b → b < a := by
      intro a b h
      unfold restringe at h
      split_ifs at h
      exact hpiv a b h
    have hG00 : 0 ≤ G0 := (Finset.sum_nonneg (fun s _ => hg0 s)).trans hG0
    have ih := cota_posto_alto N op vI vA (restringe op N φ) hpiv' hmono hdI hdA g0 hg0
      (fun e => K e.castSucc) (fun e s c s' => hK _ _ _ _) (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) zero_le_one (fun _ => le_rfl) hG0 hΔ hR
      (fun e s A q hA => hAr e.castSucc s A q (by simpa using hA))
    -- o fator do início e o fator da última aresta
    set A0 : (Fin (N + 1) → σ) → (Fin N → Ch) → ℝ := fun f' g' =>
      g0 (f' 0) * (∏ e : Fin N, K e.castSucc (f' e.castSucc) (g' e) (f' e.succ)) * 1 *
        termoF (indIgR (valH op vI vA f' g')) (restringe op N φ) with hA0
    set ind : ℝ := if Bg = ∅ then 1 else 0 with hind
    have hind0 : 0 ≤ ind := by rw [hind]; split_ifs <;> norm_num
    have hA00 : ∀ f' g', 0 ≤ A0 f' g' := by
      intro f' g'
      rw [hA0]
      have := termoF_indIgR_nonneg (valH op vI vA f' g') (restringe op N φ)
      have := Finset.prod_nonneg (fun (e : Fin N) (_ : e ∈ Finset.univ) =>
        hK e.castSucc (f' e.castSucc) (g' e) (f' e.succ))
      have := hg0 (f' 0)
      positivity
    -- cota pontual
    have hpt : ∀ (f' : Fin (N + 1) → σ) (g' : Fin N → Ch) (s' : σ) (c : Ch),
        g0 ((Fin.snoc f' s' : Fin (N + 2) → σ) 0) *
          (∏ e : Fin (N + 1), K e ((Fin.snoc f' s' : Fin (N + 2) → σ) e.castSucc)
            ((Fin.snoc g' c : Fin (N + 1) → Ch) e) ((Fin.snoc f' s' : Fin (N + 2) → σ) e.succ)) *
          gN ((Fin.snoc f' s' : Fin (N + 2) → σ) (Fin.last (N + 1))) *
          termoF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
            (Fin.snoc g' c : Fin (N + 1) → Ch))) φ
        ≤ A0 f' g' * (ind * (K (Fin.last N) (f' (Fin.last N)) c s' * gN s' *
            ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
              then (1 : ℝ) else 0))) := by
      intro f' g' s' c
      have e0 : (Fin.snoc f' s' : Fin (N + 2) → σ) 0 = f' 0 := by
        have : (0 : Fin (N + 2)) = Fin.castSucc (0 : Fin (N + 1)) := rfl
        rw [this, Fin.snoc_castSucc]
      have eL : (Fin.snoc f' s' : Fin (N + 2) → σ) (Fin.last (N + 1)) = s' := Fin.snoc_last _ _
      have eP : ∏ e : Fin (N + 1), K e ((Fin.snoc f' s' : Fin (N + 2) → σ) e.castSucc)
            ((Fin.snoc g' c : Fin (N + 1) → Ch) e) ((Fin.snoc f' s' : Fin (N + 2) → σ) e.succ)
          = (∏ e : Fin N, K e.castSucc (f' e.castSucc) (g' e) (f' e.succ)) *
              K (Fin.last N) (f' (Fin.last N)) c s' := by
        rw [Fin.prod_univ_castSucc]
        congr 1
        · refine Finset.prod_congr rfl (fun e _ => ?_)
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        · rw [Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last, Fin.snoc_last]
      rw [e0, eL, eP]
      have hsp := termoF_split op vI vA φ hpiv hmono hdA f' s' g' c
      have hKl := hK (Fin.last N) (f' (Fin.last N)) c s'
      have hg := hgN0 s'
      have hP : ∀ e : Fin N, 0 ≤ K e.castSucc (f' e.castSucc) (g' e) (f' e.succ) :=
        fun e => hK _ _ _ _
      have hPP := Finset.prod_nonneg (fun (e : Fin N) (_ : e ∈ Finset.univ) => hP e)
      have hg0' := hg0 (f' 0)
      calc g0 (f' 0) * ((∏ e : Fin N, K e.castSucc (f' e.castSucc) (g' e) (f' e.succ)) *
              K (Fin.last N) (f' (Fin.last N)) c s') * gN s' *
            termoF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
              (Fin.snoc g' c : Fin (N + 1) → Ch))) φ
          ≤ g0 (f' 0) * ((∏ e : Fin N, K e.castSucc (f' e.castSucc) (g' e) (f' e.succ)) *
              K (Fin.last N) (f' (Fin.last N)) c s') * gN s' *
            (termoF (indIgR (valH op vI vA f' g')) (restringe op N φ) * (ind *
              ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
                then (1 : ℝ) else 0))) := by
            apply mul_le_mul_of_nonneg_left hsp
            positivity
        _ = A0 f' g' * (ind * (K (Fin.last N) (f' (Fin.last N)) c s' * gN s' *
              ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
                then (1 : ℝ) else 0))) := by
            rw [hA0]; ring
    -- a soma na última aresta
    have hult : ∀ (f' : Fin (N + 1) → σ) (g' : Fin N → Ch),
        ∑ s' : σ, ∑ c : Ch, K (Fin.last N) (f' (Fin.last N)) c s' * gN s' *
          ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
            then (1 : ℝ) else 0)
        ≤ Γ * (Rr * Δ ^ C.card) := by
      intro f' g'
      have h1 := hAr (Fin.last N) (f' (Fin.last N)) C (qPiv op vI vA φ f' g')
        (fun a ha => by simpa [hC] using (Finset.mem_filter.mp ha).2.1)
      calc ∑ s' : σ, ∑ c : Ch, K (Fin.last N) (f' (Fin.last N)) c s' * gN s' *
            ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
              then (1 : ℝ) else 0)
          ≤ ∑ s' : σ, ∑ c : Ch, Γ * (K (Fin.last N) (f' (Fin.last N)) c s' *
            ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
              then (1 : ℝ) else 0)) := by
            refine Finset.sum_le_sum (fun s' _ => Finset.sum_le_sum (fun c _ => ?_))
            have hp0 : 0 ≤ ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' =
                some (qPiv op vI vA φ f' g' a) then (1 : ℝ) else 0) :=
              Finset.prod_nonneg (fun a _ => by split_ifs <;> norm_num)
            have hk := hK (Fin.last N) (f' (Fin.last N)) c s'
            have := hgN s'
            nlinarith [mul_nonneg hk hp0]
        _ = Γ * ∑ s' : σ, ∑ c : Ch, K (Fin.last N) (f' (Fin.last N)) c s' *
            ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
              then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
        _ ≤ Γ * (Rr * Δ ^ C.card) := mul_le_mul_of_nonneg_left h1 hΓ
    -- montagem
    rw [soma_snoc]
    calc ∑ f' : Fin (N + 1) → σ, ∑ g' : Fin N → Ch, ∑ s' : σ, ∑ c : Ch,
          g0 ((Fin.snoc f' s' : Fin (N + 2) → σ) 0) *
            (∏ e : Fin (N + 1), K e ((Fin.snoc f' s' : Fin (N + 2) → σ) e.castSucc)
              ((Fin.snoc g' c : Fin (N + 1) → Ch) e) ((Fin.snoc f' s' : Fin (N + 2) → σ) e.succ)) *
            gN ((Fin.snoc f' s' : Fin (N + 2) → σ) (Fin.last (N + 1))) *
            termoF (indIgR (valH op vI vA (Fin.snoc f' s' : Fin (N + 2) → σ)
              (Fin.snoc g' c : Fin (N + 1) → Ch))) φ
        ≤ ∑ f' : Fin (N + 1) → σ, ∑ g' : Fin N → Ch, ∑ s' : σ, ∑ c : Ch,
            A0 f' g' * (ind * (K (Fin.last N) (f' (Fin.last N)) c s' * gN s' *
              ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
                then (1 : ℝ) else 0))) :=
          Finset.sum_le_sum (fun f' _ => Finset.sum_le_sum (fun g' _ =>
            Finset.sum_le_sum (fun s' _ => Finset.sum_le_sum (fun c _ => hpt f' g' s' c))))
      _ = ∑ f' : Fin (N + 1) → σ, ∑ g' : Fin N → Ch, A0 f' g' * (ind *
            ∑ s' : σ, ∑ c : Ch, K (Fin.last N) (f' (Fin.last N)) c s' * gN s' *
              ∏ a ∈ C, (if vA a (f' (Fin.last N)) c s' = some (qPiv op vI vA φ f' g' a)
                then (1 : ℝ) else 0)) := by
          refine Finset.sum_congr rfl (fun f' _ => Finset.sum_congr rfl (fun g' _ => ?_))
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ f' : Fin (N + 1) → σ, ∑ g' : Fin N → Ch, A0 f' g' * (ind * (Γ * (Rr * Δ ^ C.card))) := by
          refine Finset.sum_le_sum (fun f' _ => Finset.sum_le_sum (fun g' _ => ?_))
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hult f' g') hind0) (hA00 f' g')
      _ = (∑ f' : Fin (N + 1) → σ, ∑ g' : Fin N → Ch, A0 f' g') * (ind * (Γ * (Rr * Δ ^ C.card))) := by
          rw [Finset.sum_mul]; simp_rw [Finset.sum_mul]
      _ ≤ (G0 * Rr ^ N * Δ ^ posto (restringe op N φ) * 1) * (ind * (Γ * (Rr * Δ ^ C.card))) := by
          apply mul_le_mul_of_nonneg_right ih
          have : 0 ≤ Δ ^ C.card := pow_nonneg hΔ _
          positivity
      _ ≤ G0 * Rr ^ (N + 1) * Δ ^ posto φ * Γ := by
          rw [hind]
          split_ifs with hB
          · have hps := posto_split op N φ
            have hB0 : Bg.card = 0 := by rw [hB]; rfl
            rw [← hBg, ← hC, hB0, add_zero] at hps
            rw [hps, pow_add, pow_succ]
            ring_nf
            exact le_rfl
          · rw [zero_mul, mul_zero]
            have : 0 ≤ Δ ^ posto φ := pow_nonneg hΔ _
            positivity

end H1Lichtman

#print axioms H1Lichtman.cota_posto_alto
