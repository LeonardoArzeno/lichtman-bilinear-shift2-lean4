/-
# Os testes de bom estado entre os pontos críticos   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Segunda peça do item (d) da etapa 1.3 (média nas
  bases, Lichtman Prop. 10.2): "enumerate the products, prime choices and integer translates in the
  two good-state tests; their indicators are constant between the resulting boundary values of r".

DEFINIÇÕES
  evita F α β  : nenhum ponto (k ± δ)/q, (q, δ) ∈ F, q ≠ 0, k ∈ ℤ, cai em [α, β].
  fam1 t       : as frequências do teste 1, (m·d_l, Y^{−7/10}) com 1 ≤ m ≤ Y^{1/5}.
  fam2 t       : as do teste 2, ((d_l Z − d_{l'} Z')·∏T_f, 100·e^{−λ_{i*}}).
  famB t       = fam1 t ∪ fam2 t.
  critVals F u ℓ : os pontos (k ± δ)/q com k num intervalo de inteiros que cobre a janela [u − ℓ, u + ℓ].

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `entre_af`, `lt_const`, `le_const` : |qρ − k| < δ (ou ≤ δ) não muda em [α, β] se (k ± δ)/q ∉ [α, β].
  * `teste1_const`, `teste2_const`, `bomR_const` : evita (famB t) α β ⟹ bomR t constante em [α, β].
  * `mem_critVals` : um ponto crítico na janela pertence a critVals.
  * `card_critVals` : #critVals F u ℓ ≤ Σ_{(q,δ) ∈ F} 2(2|q|ℓ + 2|δ| + 1)  (ℓ ≥ 0).
  * `celulas_ponto` : um ponto está em no máximo duas células fechadas [k/K, (k+1)/K].

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (9.15)–(9.16) e a prova da Prop. 10.2.
-/
import H13CoordRel
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Constância de `|qρ − k| < δ` entre os pontos críticos -/

theorem entre_af {q k c ρ ρ' α β : ℝ} (hq : q ≠ 0) (hρ : ρ ∈ Set.Icc α β) (hρ' : ρ' ∈ Set.Icc α β)
    (h : 0 ≤ (c - (q * ρ - k)) * ((q * ρ' - k) - c)) : (k + c) / q ∈ Set.Icc α β := by
  set z := (k + c) / q with hz
  have hqz : q * z = k + c := by rw [hz]; field_simp
  have e : (c - (q * ρ - k)) * ((q * ρ' - k) - c) = (q * q) * ((z - ρ) * (ρ' - z)) := by
    have e1 : (c - (q * ρ - k)) = q * (z - ρ) := by rw [mul_sub, hqz]; ring
    have e2 : ((q * ρ' - k) - c) = q * (ρ' - z) := by rw [mul_sub, hqz]; ring
    rw [e1, e2]; ring
  rw [e] at h
  have hq2 : 0 < q * q := mul_self_pos.mpr hq
  have h' : 0 ≤ (z - ρ) * (ρ' - z) := by
    by_contra hX
    push_neg at hX
    have := mul_neg_of_pos_of_neg hq2 hX
    linarith
  obtain ⟨ha, hb⟩ := hρ
  obtain ⟨ha', hb'⟩ := hρ'
  constructor
  · by_contra hz'
    push_neg at hz'
    have h1 : z - ρ < 0 := by linarith
    have h2 : 0 < ρ' - z := by linarith
    have := mul_neg_of_neg_of_pos h1 h2
    linarith
  · by_contra hz'
    push_neg at hz'
    have h1 : 0 < z - ρ := by linarith
    have h2 : ρ' - z < 0 := by linarith
    have := mul_neg_of_pos_of_neg h1 h2
    linarith

theorem lt_const {q k δ ρ ρ' α β : ℝ} (hρ : ρ ∈ Set.Icc α β) (hρ' : ρ' ∈ Set.Icc α β)
    (hav : q ≠ 0 → (k + δ) / q ∉ Set.Icc α β ∧ (k - δ) / q ∉ Set.Icc α β)
    (h : |q * ρ - k| < δ) : |q * ρ' - k| < δ := by
  by_cases hq : q = 0
  · subst hq; simpa using h
  obtain ⟨h1, h2⟩ := hav hq
  obtain ⟨hl, hu⟩ := abs_lt.mp h
  by_contra hc
  push_neg at hc
  rcases le_abs'.mp hc with hn | hp
  · apply h2
    have hprod : 0 ≤ (-δ - (q * ρ - k)) * ((q * ρ' - k) - -δ) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have := entre_af hq hρ hρ' hprod
    rwa [← sub_eq_add_neg] at this
  · apply h1
    have hprod : 0 ≤ (δ - (q * ρ - k)) * ((q * ρ' - k) - δ) :=
      mul_nonneg (by linarith) (by linarith)
    exact entre_af hq hρ hρ' hprod

theorem le_const {q k δ ρ ρ' α β : ℝ} (hρ : ρ ∈ Set.Icc α β) (hρ' : ρ' ∈ Set.Icc α β)
    (hav : q ≠ 0 → (k + δ) / q ∉ Set.Icc α β ∧ (k - δ) / q ∉ Set.Icc α β)
    (h : |q * ρ - k| ≤ δ) : |q * ρ' - k| ≤ δ := by
  by_cases hq : q = 0
  · subst hq; simpa using h
  obtain ⟨h1, h2⟩ := hav hq
  obtain ⟨hl, hu⟩ := abs_le.mp h
  by_contra hc
  push_neg at hc
  rcases lt_abs.mp hc with hp | hn
  · apply h1
    have hprod : 0 ≤ (δ - (q * ρ - k)) * ((q * ρ' - k) - δ) :=
      mul_nonneg (by linarith) (by linarith)
    exact entre_af hq hρ hρ' hprod
  · apply h2
    have hprod : 0 ≤ (-δ - (q * ρ - k)) * ((q * ρ' - k) - -δ) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have := entre_af hq hρ hρ' hprod
    rwa [← sub_eq_add_neg] at this

/-! ## 2. As famílias de frequências dos testes e a evitação -/

/-- Nenhum ponto crítico `(k ± δ)/q` da família `F` em `[α, β]`. -/
def evita (F : Finset (ℝ × ℝ)) (α β : ℝ) : Prop :=
  ∀ p ∈ F, p.1 ≠ 0 → ∀ k : ℤ, ((k : ℝ) + p.2) / p.1 ∉ Set.Icc α β ∧ ((k : ℝ) - p.2) / p.1 ∉ Set.Icc α β

theorem evita_mono {F G : Finset (ℝ × ℝ)} (h : F ⊆ G) {α β : ℝ} (hG : evita G α β) : evita F α β :=
  fun p hp => hG p (h hp)

namespace DadosOp

variable {O : DadosOp}

section defs
variable (O : DadosOp)

/-- As frequências do teste 1: `q = m·d_l`, `δ = Y^{−7/10}`. -/
noncomputable def fam1 (t : O.J → Fin (O.nA + 1) → ℕ) : Finset (ℝ × ℝ) :=
  ((Finset.univ : Finset (O.J → Fin (O.nA + 1))) ×ˢ Finset.Icc 1 ⌊O.Y ^ (1 / 5 : ℝ)⌋₊).image
    (fun p => (((p.2 : ℕ) : ℝ) * (prodTup (dPos t p.1) : ℝ), O.Y ^ (-(7 / 10 : ℝ))))

/-- As frequências do teste 2: `q = (d_l Z − d_{l'} Z')·∏T_f`, `δ = 100·e^{−λ_{i*}}`. -/
noncomputable def fam2 (t : O.J → Fin (O.nA + 1) → ℕ) : Finset (ℝ × ℝ) :=
  (O.J.powerset).biUnion (fun I => (O.escT I).biUnion (fun tf =>
    (((Finset.univ : Finset (O.J → Fin (O.nA + 1))) ×ˢ (Finset.univ : Finset (O.J → Fin (O.nA + 1))))
      ×ˢ (O.prodsZ I (I.sup id) ×ˢ O.prodsZ I (I.sup id))).image
      (fun p => ((((prodTup (dPos t p.1.1) * p.2.1 : ℕ) : ℝ) - ((prodTup (dPos t p.1.2) * p.2.2 : ℕ) : ℝ)) *
          ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ), 100 * Real.exp (-lam O.α O.x (I.sup id))))))

/-- Todas as frequências dos dois testes. -/
noncomputable def famB (t : O.J → Fin (O.nA + 1) → ℕ) : Finset (ℝ × ℝ) := O.fam1 t ∪ O.fam2 t

end defs

theorem mem_fam1 (t : O.J → Fin (O.nA + 1) → ℕ) (l : O.J → Fin (O.nA + 1)) {m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : (m : ℝ) ≤ O.Y ^ (1 / 5 : ℝ)) :
    ((m : ℝ) * (prodTup (dPos t l) : ℝ), O.Y ^ (-(7 / 10 : ℝ))) ∈ O.fam1 t := by
  unfold fam1
  refine Finset.mem_image.mpr ⟨(l, m), Finset.mem_product.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  exact Finset.mem_Icc.mpr ⟨hm1, Nat.le_floor hm2⟩

theorem mem_fam2 (t : O.J → Fin (O.nA + 1) → ℕ) {I : Finset ℕ} (hI : I ∈ O.J.powerset)
    {tf : (O.J \ I : Finset ℕ) → ℕ} (htf : tf ∈ O.escT I) (l l' : O.J → Fin (O.nA + 1))
    {Z Z' : ℕ} (hZ : Z ∈ O.prodsZ I (I.sup id)) (hZ' : Z' ∈ O.prodsZ I (I.sup id)) :
    (((((prodTup (dPos t l) * Z : ℕ) : ℝ) - ((prodTup (dPos t l') * Z' : ℕ) : ℝ)) *
        ((∏ i : (O.J \ I : Finset ℕ), tf i : ℕ) : ℝ)), 100 * Real.exp (-lam O.α O.x (I.sup id)))
      ∈ O.fam2 t := by
  unfold fam2
  refine Finset.mem_biUnion.mpr ⟨I, hI, Finset.mem_biUnion.mpr ⟨tf, htf, ?_⟩⟩
  refine Finset.mem_image.mpr ⟨((l, l'), (Z, Z')), ?_, rfl⟩
  exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
    Finset.mem_product.mpr ⟨hZ, hZ'⟩⟩

theorem teste1_const (t : O.J → Fin (O.nA + 1) → ℕ) {α β ρ ρ' : ℝ} (hρ : ρ ∈ Set.Icc α β)
    (hρ' : ρ' ∈ Set.Icc α β) (hev : evita (O.fam1 t) α β) (h : O.teste1 t ρ) : O.teste1 t ρ' := by
  intro l m hm1 hm2 k
  have h0 := h l m hm1 hm2 k
  by_contra hc
  push_neg at hc
  have hmem := O.mem_fam1 t l hm1 hm2
  have := le_const (k := (k : ℝ)) hρ' hρ (fun hq => hev _ hmem hq k) hc
  linarith

theorem TfRuim_const (I : Finset ℕ) (hI : I ∈ O.J.powerset) (t : O.J → Fin (O.nA + 1) → ℕ)
    {tf : (O.J \ I : Finset ℕ) → ℕ} (htf : tf ∈ O.escT I) {α β ρ ρ' : ℝ} (hρ : ρ ∈ Set.Icc α β)
    (hρ' : ρ' ∈ Set.Icc α β) (hev : evita (O.fam2 t) α β) (h : O.TfRuim I t ρ tf) :
    O.TfRuim I t ρ' tf := by
  obtain ⟨l, l', Z, hZ, Z', hZ', hne, k, hk⟩ := h
  refine ⟨l, l', Z, hZ, Z', hZ', hne, k, ?_⟩
  have hmem := O.mem_fam2 t hI htf l l' hZ hZ'
  exact lt_const (k := (k : ℝ)) hρ hρ' (fun hq => hev _ hmem hq k) hk

theorem teste2_const (t : O.J → Fin (O.nA + 1) → ℕ) {α β ρ ρ' : ℝ} (hρ : ρ ∈ Set.Icc α β)
    (hρ' : ρ' ∈ Set.Icc α β) (hev : evita (O.fam2 t) α β) (h : O.teste2 t ρ) : O.teste2 t ρ' := by
  classical
  intro I hI hne
  have h0 := h I hI hne
  have hs : ∑ tf ∈ O.escT I, (if O.TfRuim I t ρ' tf then O.pesoTf I tf else 0) =
      ∑ tf ∈ O.escT I, (if O.TfRuim I t ρ tf then O.pesoTf I tf else 0) := by
    refine Finset.sum_congr rfl (fun tf htf => ?_)
    by_cases hr : O.TfRuim I t ρ tf
    · rw [if_pos hr, if_pos (O.TfRuim_const I hI t htf hρ hρ' hev hr)]
    · rw [if_neg hr, if_neg (fun h' => hr (O.TfRuim_const I hI t htf hρ' hρ hev h'))]
  rw [hs]
  exact h0

/-- **Os testes são constantes entre os pontos críticos.** -/
theorem bomR_const (t : O.J → Fin (O.nA + 1) → ℕ) {α β ρ ρ' : ℝ} (hρ : ρ ∈ Set.Icc α β)
    (hρ' : ρ' ∈ Set.Icc α β) (hev : evita (O.famB t) α β) : O.bomR t ρ ↔ O.bomR t ρ' := by
  have h1 : evita (O.fam1 t) α β := evita_mono Finset.subset_union_left hev
  have h2 : evita (O.fam2 t) α β := evita_mono Finset.subset_union_right hev
  constructor
  · rintro ⟨a, b⟩
    exact ⟨O.teste1_const t hρ hρ' h1 a, O.teste2_const t hρ hρ' h2 b⟩
  · rintro ⟨a, b⟩
    exact ⟨O.teste1_const t hρ' hρ h1 a, O.teste2_const t hρ' hρ h2 b⟩

end DadosOp

/-! ## 3. Os pontos críticos numa janela e a sua contagem -/

open Classical in
/-- Os pontos críticos `(k ± δ)/q` da família `F` que podem cair em `[u − ℓ, u + ℓ]`. -/
noncomputable def critVals (F : Finset (ℝ × ℝ)) (u ℓ : ℝ) : Finset ℝ :=
  F.biUnion (fun p => ((({p.2, -p.2} : Finset ℝ) ×ˢ
    Finset.Icc ⌈p.1 * u - |p.1| * ℓ - |p.2|⌉ ⌊p.1 * u + |p.1| * ℓ + |p.2|⌋).image
      (fun z : ℝ × ℤ => ((z.2 : ℝ) + z.1) / p.1)))

theorem mem_critVals {F : Finset (ℝ × ℝ)} {p : ℝ × ℝ} (hp : p ∈ F) (hq : p.1 ≠ 0) {σ : ℝ}
    (hσ : σ = p.2 ∨ σ = -p.2) {k : ℤ} {u ℓ : ℝ} (hw : |((k : ℝ) + σ) / p.1 - u| ≤ ℓ) :
    ((k : ℝ) + σ) / p.1 ∈ critVals F u ℓ := by
  classical
  unfold critVals
  refine Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_image.mpr ⟨(σ, k), ?_, rfl⟩⟩
  have habs : |σ| = |p.2| := by rcases hσ with h | h <;> rw [h]; simp
  have e : (k : ℝ) + σ - p.1 * u = p.1 * (((k : ℝ) + σ) / p.1 - u) := by field_simp
  have hb : |(k : ℝ) + σ - p.1 * u| ≤ |p.1| * ℓ := by
    rw [e, abs_mul]
    exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  have hs1 := neg_abs_le σ
  have hs2 := le_abs_self σ
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
  · rcases hσ with h | h <;> simp [h]
  · apply Int.ceil_le.mpr; linarith
  · apply Int.le_floor.mpr; linarith

theorem card_Icc_ceil_floor {a b : ℝ} (hab : a ≤ b + 1) :
    ((Finset.Icc ⌈a⌉ ⌊b⌋).card : ℝ) ≤ b - a + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le b
  have h2 := Int.le_ceil a
  rcases le_or_gt (⌊b⌋ + 1 - ⌈a⌉) 0 with h | h
  · rw [Int.toNat_of_nonpos h]; simp; linarith
  · have e : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℤ) = ⌊b⌋ + 1 - ⌈a⌉ := Int.toNat_of_nonneg h.le
    have e' : (((⌊b⌋ + 1 - ⌈a⌉).toNat : ℕ) : ℝ) = ((⌊b⌋ : ℝ) + 1 - ⌈a⌉) := by
      exact_mod_cast e
    rw [e']
    linarith

/-- **Contagem dos pontos críticos numa janela**: `≤ Σ_{(q,δ) ∈ F} 2(2|q|ℓ + 2|δ| + 1)`. -/
theorem card_critVals (F : Finset (ℝ × ℝ)) (u : ℝ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    ((critVals F u ℓ).card : ℝ) ≤ ∑ p ∈ F, 2 * (2 * |p.1| * ℓ + 2 * |p.2| + 1) := by
  classical
  unfold critVals
  calc ((F.biUnion _).card : ℝ) ≤ ∑ p ∈ F, ((((({p.2, -p.2} : Finset ℝ) ×ˢ
          Finset.Icc ⌈p.1 * u - |p.1| * ℓ - |p.2|⌉ ⌊p.1 * u + |p.1| * ℓ + |p.2|⌋).image
            (fun z : ℝ × ℤ => ((z.2 : ℝ) + z.1) / p.1)).card : ℕ) : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ p ∈ F, 2 * (2 * |p.1| * ℓ + 2 * |p.2| + 1) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        refine le_trans (Nat.cast_le.mpr Finset.card_image_le) ?_
        rw [Finset.card_product, Nat.cast_mul]
        have h2 : (({p.2, -p.2} : Finset ℝ).card : ℝ) ≤ 2 := by
          have := Finset.card_insert_le p.2 ({-p.2} : Finset ℝ)
          rw [Finset.card_singleton] at this
          exact_mod_cast this
        have hab : p.1 * u - |p.1| * ℓ - |p.2| ≤ p.1 * u + |p.1| * ℓ + |p.2| + 1 := by
          have := abs_nonneg p.1
          have := abs_nonneg p.2
          nlinarith
        have h3 := card_Icc_ceil_floor hab
        have h3' : ((Finset.Icc ⌈p.1 * u - |p.1| * ℓ - |p.2|⌉ ⌊p.1 * u + |p.1| * ℓ + |p.2|⌋).card : ℝ)
            ≤ 2 * |p.1| * ℓ + 2 * |p.2| + 1 := by linarith
        have h0 : (0 : ℝ) ≤ ((Finset.Icc ⌈p.1 * u - |p.1| * ℓ - |p.2|⌉
            ⌊p.1 * u + |p.1| * ℓ + |p.2|⌋).card : ℝ) := Nat.cast_nonneg _
        calc (({p.2, -p.2} : Finset ℝ).card : ℝ) * ((Finset.Icc ⌈p.1 * u - |p.1| * ℓ - |p.2|⌉
              ⌊p.1 * u + |p.1| * ℓ + |p.2|⌋).card : ℝ)
            ≤ 2 * ((Finset.Icc ⌈p.1 * u - |p.1| * ℓ - |p.2|⌉ ⌊p.1 * u + |p.1| * ℓ + |p.2|⌋).card : ℝ) :=
              mul_le_mul_of_nonneg_right h2 h0
          _ ≤ 2 * (2 * |p.1| * ℓ + 2 * |p.2| + 1) := by linarith

/-! ## 4. Células de `r` que contêm um ponto -/

/-- **Um ponto está em no máximo duas células fechadas** `[k/K, (k+1)/K]`. -/
theorem celulas_ponto {K : ℕ} (hK : 0 < K) (r : ℝ) :
    ((Finset.range K).filter (fun k : ℕ => (k : ℝ) / K ≤ r ∧ r ≤ ((k : ℝ) + 1) / K)).card ≤ 2 := by
  have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
  set n := ⌊(K : ℝ) * r⌋₊ with hn
  have hsub : (Finset.range K).filter (fun k : ℕ => (k : ℝ) / K ≤ r ∧ r ≤ ((k : ℝ) + 1) / K) ⊆
      ({n - 1, n} : Finset ℕ) := by
    intro k hk
    have hk' := Finset.mem_filter.mp hk
    obtain ⟨h1, h2⟩ := hk'.2
    have h1' : (k : ℝ) ≤ K * r := by rwa [div_le_iff₀ hK0, mul_comm] at h1
    have h2' : (K : ℝ) * r ≤ ((k + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ hK0] at h2; push_cast; linarith
    have hk1 : k ≤ n := Nat.le_floor h1'
    have hk2 : n ≤ k + 1 := by
      have := Nat.floor_le_floor h2'
      rwa [Nat.floor_natCast] at this
    have : k = n - 1 ∨ k = n := by omega
    rcases this with h | h <;> simp [h]
  calc _ ≤ ({n - 1, n} : Finset ℕ).card := Finset.card_le_card hsub
    _ ≤ 2 := by
      have := Finset.card_insert_le (n - 1) ({n} : Finset ℕ)
      rw [Finset.card_singleton] at this
      exact this

end H1Lichtman

#print axioms H1Lichtman.DadosOp.bomR_const
#print axioms H1Lichtman.card_critVals
#print axioms H1Lichtman.mem_critVals
#print axioms H1Lichtman.celulas_ponto
