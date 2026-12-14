/-
# A norma da aresta limpa da aresta média   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue até terminar". Lichtman (11.11) com Lü–Wang–Wu (4.46): a parte limpa da
  aresta média (sem guardar primos e sem promoções) tem norma pequena em L²(m). A exclusão a_i ≠ b_i
  através da aresta (parte de `compat`) é tratada por inclusão–exclusão e acoplamento.

DEFINIÇÕES
  kLimpo D s c s' = transM bwMedio D s c s' se c.2 = ∅ e nenhum primo que chega está pendente; 0 senão.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `norma2_soma_le` : ‖Σ_{i∈T} f_i‖²_m ≤ #T·Σ_{i∈T} ‖f_i‖²_m.
  * `acoplamento` : se ‖K‖² ≤ ρ² em L²(m), o núcleo K(s,s')·[g(s) = h(s')] também tem norma² ≤ ρ².
  * `incl_excl_ne` : [a_i ≠ b_i para todo i] = Σ_{I} (−1)^{|I|}·[a|_I = b|_I].
  * `ne_de_dPos`, `limpo_eq_enl` : (nA+1)^k·kLimpo(s, (l, ∅), s') = kerEnl_l(s, s')·[a_i ≠ b_i para todo i].
  * `norma_limpa` : ‖E^{limpa}‖²_{L²(m)} ≤ 4^k·(VY)^{−2}·21·Cbloco(2816, Y, ⌊L^{A₀}⌋, N, Ξ)²,
    se 1 ≤ DYM, 1 ≤ Y, 1 ≤ N, Ξ > 0 e 1/(N+1) + Ξ/Y ≤ 2L^{A₀}/Y.

HIPÓTESES (não provadas aqui)
  * `Hip`, `HipSup`, V_i > 0, D > 0.

DE ONDE VÊM AS HIPÓTESES
  * Hip, HipSup: Lichtman (3.1), (6.1), §11.
-/
import H13LimpaEstados
import Mathlib.Tactic

open Finset CircleMethod

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Ferramentas abstratas -/

/-- Cauchy–Schwarz numa soma finita de vetores: `‖Σ_{i∈T} f_i‖²_m ≤ #T·Σ_{i∈T} ‖f_i‖²_m`. -/
theorem norma2_soma_le {σ ι : Type*} [Fintype σ] (m : σ → ℝ) (hm : ∀ s, 0 ≤ m s)
    (T : Finset ι) (f : ι → σ → ℂ) :
    ∑ s, m s * ‖∑ i ∈ T, f i s‖ ^ 2 ≤ T.card * ∑ i ∈ T, ∑ s, m s * ‖f i s‖ ^ 2 := by
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  have h1 : ‖∑ i ∈ T, f i s‖ ^ 2 ≤ (∑ i ∈ T, ‖f i s‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
  have h2 : (∑ i ∈ T, ‖f i s‖) ^ 2 ≤ T.card * ∑ i ∈ T, ‖f i s‖ ^ 2 := sq_sum_le_card_mul_sum_sq
  rw [← Finset.mul_sum]
  calc m s * ‖∑ i ∈ T, f i s‖ ^ 2 ≤ m s * (T.card * ∑ i ∈ T, ‖f i s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (hm s)
    _ = T.card * (m s * ∑ i ∈ T, ‖f i s‖ ^ 2) := by ring

/-- **Acoplamento**: multiplicar o núcleo por `[g(s) = h(s')]` não aumenta a norma em L²(m). -/
theorem acoplamento {σ β : Type*} [Fintype σ] [DecidableEq β] (m : σ → ℝ) (hm : ∀ s, 0 ≤ m s)
    (K : σ → σ → ℂ) {ρ2 : ℝ}
    (hK : ∀ u : σ → ℂ, ∑ s, m s * ‖∑ s', K s s' * u s'‖ ^ 2 ≤ ρ2 * ∑ s, m s * ‖u s‖ ^ 2)
    (hρ : 0 ≤ ρ2) (g h : σ → β) (u : σ → ℂ) :
    ∑ s, m s * ‖∑ s', (K s s' * (if g s = h s' then 1 else 0)) * u s'‖ ^ 2 ≤
      ρ2 * ∑ s, m s * ‖u s‖ ^ 2 := by
  classical
  set up : β → σ → ℂ := fun p s' => if h s' = p then u s' else 0 with hup
  have hpt : ∀ s, ∑ s', (K s s' * (if g s = h s' then 1 else 0)) * u s' =
      ∑ s', K s s' * up (g s) s' := by
    intro s
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    simp only [hup]
    by_cases h1 : g s = h s'
    · rw [if_pos h1, if_pos h1.symm]; ring
    · rw [if_neg h1, if_neg (fun h2 => h1 h2.symm)]; ring
  simp_rw [hpt]
  set Pg := Finset.univ.image g with hPg
  calc ∑ s, m s * ‖∑ s', K s s' * up (g s) s'‖ ^ 2
      ≤ ∑ p ∈ Pg, ∑ s, m s * ‖∑ s', K s s' * up p s'‖ ^ 2 := by
        rw [Finset.sum_comm]
        apply Finset.sum_le_sum
        intro s _
        have hmem : g s ∈ Pg := Finset.mem_image_of_mem g (Finset.mem_univ s)
        exact Finset.single_le_sum (f := fun p => m s * ‖∑ s', K s s' * up p s'‖ ^ 2)
          (fun p _ => mul_nonneg (hm s) (sq_nonneg _)) hmem
    _ ≤ ∑ p ∈ Pg, ρ2 * ∑ s, m s * ‖up p s‖ ^ 2 := Finset.sum_le_sum (fun p _ => hK (up p))
    _ = ρ2 * ∑ s, m s * ∑ p ∈ Pg, ‖up p s‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [Finset.mul_sum]
    _ ≤ ρ2 * ∑ s, m s * ‖u s‖ ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hρ
        apply Finset.sum_le_sum
        intro s _
        apply mul_le_mul_of_nonneg_left _ (hm s)
        simp only [hup]
        have e : ∑ p ∈ Pg, ‖(if h s = p then u s else 0)‖ ^ 2 =
            if h s ∈ Pg then ‖u s‖ ^ 2 else 0 := by
          rw [← Finset.sum_ite_eq Pg (h s) (fun _ => ‖u s‖ ^ 2)]
          refine Finset.sum_congr rfl (fun p _ => ?_)
          split_ifs <;> simp
        rw [e]
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _


/-- Inclusão–exclusão para `[∀ i, a_i ≠ b_i]`. -/
theorem incl_excl_ne {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι → ℕ) :
    (if ∀ i, a i ≠ b i then (1 : ℂ) else 0) =
      ∑ I : Finset ι, (-1 : ℂ) ^ I.card *
        (if (fun i => if i ∈ I then b i else 0) = (fun i => if i ∈ I then a i else 0)
          then 1 else 0) := by
  have h1 : (if ∀ i, a i ≠ b i then (1 : ℂ) else 0) =
      ∏ i, (1 + (-(if a i = b i then (1 : ℂ) else 0))) := by
    by_cases h : ∀ i, a i ≠ b i
    · rw [if_pos h]; symm
      apply Finset.prod_eq_one; intro i _; rw [if_neg (h i)]; ring
    · rw [if_neg h]; push Not at h
      obtain ⟨i, hi⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [if_pos hi]; ring
  rw [h1, Finset.prod_one_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl (fun I _ => ?_)
  rw [Finset.prod_neg]
  congr 1
  by_cases hI : ∀ i ∈ I, a i = b i
  · rw [Finset.prod_eq_one (fun i hi => by rw [if_pos (hI i hi)]), if_pos]
    funext i
    split_ifs with h
    · exact (hI i h).symm
    · rfl
  · push Not at hI
    obtain ⟨i, hi, hne⟩ := hI
    rw [Finset.prod_eq_zero hi (by rw [if_neg hne]), if_neg]
    intro hfun
    have := congrFun hfun i
    simp only [hi, ↓reduceIte] at this
    exact hne this.symm

namespace DadosOp

variable {O : DadosOp}

/-! ## 2. O núcleo da aresta limpa -/

open Classical in
/-- **A aresta limpa** (Lichtman `unlink`): escolha sem guardar e primos que chegam não pendentes. -/
noncomputable def kLimpo (Dd : ℝ) {B : ℕ} (s : O.SM Dd B) (c : O.Escolha) (s' : O.SM Dd B) : ℂ :=
  if c.2 = ∅ ∧ ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (c.1 i), ℓ) ∈ s.1.2.2 then
    O.transM bwMedio Dd s.1 c s'.1 else 0

theorem ne_de_dPos {n : ℕ} {t t' : O.J → Fin (n + 1) → ℕ} (ht' : ∀ i, Function.Injective (t' i))
    (l : O.J → Fin (n + 1)) (hd : dPos t' l = dPos t l) (i : O.J) (j : Fin (n + 1))
    (hj : j ≠ l i) : t' i (l i) ≠ t i j := by
  obtain ⟨j', hj'⟩ := Fin.exists_succAbove_eq hj
  have e1 : t i j = dPos t l i j' := by
    rw [← hj']
    have := ins_apply_succAbove l (bPos t l) (dPos t l) i j'
    rw [ins_bPos_dPos] at this
    exact this
  have e2 : t' i ((l i).succAbove j') = dPos t' l i j' := by
    have := ins_apply_succAbove l (bPos t' l) (dPos t' l) i j'
    rw [ins_bPos_dPos] at this
    exact this
  rw [e1, ← hd, ← e2]
  intro h
  exact Fin.succAbove_ne (l i) j' (ht' i h).symm

open Classical in
/-- `(nA+1)^k·kLimpo = kerEnl·[a_i ≠ b_i para todo i]`. -/
theorem limpo_eq_enl {Dd : ℝ} {B : ℕ} (l : O.J → Fin (O.nA + 1)) (s s' : O.SM Dd B) :
    ((O.nA + 1 : ℂ) ^ O.J.card) * O.kLimpo Dd s (l, ∅) s' =
      O.kerEnl Dd l s.1 s'.1 *
        (if ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i) then 1 else 0) := by
  have hinj' := fun i => (mem_Tup.mp (mem_SM s').1 i).2
  have hcons := consist_SM s'
  unfold kLimpo
  by_cases hpend : ∀ i : O.J, ¬ ∃ ℓ, (s'.1.2.1 i (l i), ℓ) ∈ s.1.2.2
  · rw [if_pos ⟨rfl, hpend⟩]
    have hmem : O.memNova s.1.2.2 (l, ∅) s.1.1 s.1.2.1 s'.1.2.1 = s.1.2.2 := by
      unfold memNova
      simp only [Finset.image_empty, Finset.union_empty]
      apply Finset.filter_true_of_mem
      intro q hq i heq
      exact hpend i ⟨q.2, by rw [← heq]; exact hq⟩
    have hfc : ∀ i : O.J, fatorChega bwMedio s.1.2.2 (s'.1.2.1 i (l i)) s'.1.1 =
        1 / ((s'.1.2.1 i (l i) : ℝ) + 1) := by
      intro i; unfold fatorChega; rw [if_neg (hpend i)]; rfl
    have hiff : (compat l s.1.2.1 s'.1.2.1 ∧ Dd ≤ (prodTup (dPos s.1.2.1 l) : ℝ) ∧
        (prodTup (dPos s.1.2.1 l) : ℝ) < 2 * Dd ∧
        (prodTup (dPos s.1.2.1 l) : ℤ) ∣ detN s.1.1 s'.1.1 ∧
        s'.1.2.2 = O.memNova s.1.2.2 (l, ∅) s.1.1 s.1.2.1 s'.1.2.1 ∧
        O.bomL (s.1.1, s.1.2.1) ∧ O.bomL (s'.1.1, s'.1.2.1)) ↔
        ((O.chave l s.1 = O.chave l s'.1 ∧ Dd ≤ (prodTup (dPos s.1.2.1 l) : ℝ) ∧
          (prodTup (dPos s.1.2.1 l) : ℝ) < 2 * Dd ∧
          (prodTup (dPos s.1.2.1 l) : ℤ) ∣ detN s.1.1 s'.1.1 ∧
          O.bomL (s.1.1, s.1.2.1) ∧ O.bomL (s'.1.1, s'.1.2.1)) ∧
          ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i)) := by
      rw [hmem]
      constructor
      · rintro ⟨hc, h1, h2, h3, h4, h5, h6⟩
        refine ⟨⟨?_, h1, h2, h3, h5, h6⟩, fun i => hc.2 i (l i)⟩
        unfold chave
        rw [h4, hc.1]
      · rintro ⟨⟨hk, h1, h2, h3, h5, h6⟩, hD⟩
        have hP : s.1.2.2 = s'.1.2.2 := congrArg Prod.fst hk
        have hdt : dPos s.1.2.1 l = dPos s'.1.2.1 l := congrArg Prod.snd hk
        refine ⟨⟨hdt.symm, fun i j => ?_⟩, h1, h2, h3, hP.symm, h5, h6⟩
        by_cases hj : j = l i
        · rw [hj]; exact hD i
        · exact ne_de_dPos hinj' l hdt.symm i j hj
    unfold transM kerEnl
    by_cases hE : (O.chave l s.1 = O.chave l s'.1 ∧ Dd ≤ (prodTup (dPos s.1.2.1 l) : ℝ) ∧
        (prodTup (dPos s.1.2.1 l) : ℝ) < 2 * Dd ∧
        (prodTup (dPos s.1.2.1 l) : ℤ) ∣ detN s.1.1 s'.1.1 ∧
        O.bomL (s.1.1, s.1.2.1) ∧ O.bomL (s'.1.1, s'.1.2.1)) ∧
        ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i)
    · rw [if_pos (hiff.mpr hE), if_pos hE.1, if_pos hE.2]
      simp only [Finset.prod_congr rfl (fun i _ => hfc i)]
      have hn : ((O.nA + 1 : ℝ) ^ O.J.card) ≠ 0 := by positivity
      push_cast
      field_simp
    · rw [if_neg (fun h => hE (hiff.mp h))]
      push Not at hE
      by_cases h1 : O.chave l s.1 = O.chave l s'.1 ∧ Dd ≤ (prodTup (dPos s.1.2.1 l) : ℝ) ∧
          (prodTup (dPos s.1.2.1 l) : ℝ) < 2 * Dd ∧
          (prodTup (dPos s.1.2.1 l) : ℤ) ∣ detN s.1.1 s'.1.1 ∧
          O.bomL (s.1.1, s.1.2.1) ∧ O.bomL (s'.1.1, s'.1.2.1)
      · obtain ⟨i, hi⟩ := hE h1
        have hnot : ¬ ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i) := fun h => h i hi
        rw [if_neg hnot]; simp
      · rw [if_neg h1]; simp
  · rw [if_neg (fun h => hpend h.2)]
    have hE : ¬ (O.chave l s.1 = O.chave l s'.1 ∧ Dd ≤ (prodTup (dPos s.1.2.1 l) : ℝ) ∧
        (prodTup (dPos s.1.2.1 l) : ℝ) < 2 * Dd ∧
        (prodTup (dPos s.1.2.1 l) : ℤ) ∣ detN s.1.1 s'.1.1 ∧
        O.bomL (s.1.1, s.1.2.1) ∧ O.bomL (s'.1.1, s'.1.2.1)) := by
      rintro ⟨hk, -⟩
      have hP : s.1.2.2 = s'.1.2.2 := congrArg Prod.fst hk
      push Not at hpend
      obtain ⟨i, ℓ, hiℓ⟩ := hpend
      rw [hP] at hiℓ
      exact hcons.1 _ hiℓ i (l i) rfl
    unfold kerEnl
    rw [if_neg hE]
    simp


open Classical in
/-- **A norma da aresta limpa** (Lichtman (11.11), LWW (4.46)): em L²(m),
`‖E^{limpa}‖² ≤ 4^k·(VY)^{−2}·21·Cbloco(2816, Y, ⌊L^{A₀}⌋, N, Ξ)²`. -/
theorem norma_limpa {Bb : ℝ} {Kc Pp : ℕ} (H : O.toDados.Hip Bb Kc Pp) (HS : O.HipSup)
    (hV : ∀ i ∈ O.J, 0 < O.Vi i) {Dd : ℝ} (hD : 0 < Dd) {B : ℕ} (hDYM : 1 ≤ Dd * O.Y * O.M)
    (hY1 : 1 ≤ O.Y) {N : ℕ} (hN : 1 ≤ N) {Ξ : ℝ} (hΞ : 0 < Ξ)
    (hδ : 1 / ((N : ℝ) + 1) + Ξ / O.Y ≤ raio O.L O.A₀ O.Y) (u : O.SM Dd B → ℂ) :
    norma2 (fun s => O.medM s.1) (opK (fun s c s' => O.kLimpo Dd s c s') u) ≤
      4 ^ O.J.card * ((1 / (O.V * O.Y)) ^ 2 * (21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ ^ 2)) *
        norma2 (fun s => O.medM s.1) u := by
  set ρ2 := (1 / (O.V * O.Y)) ^ 2 * (21 * Cbloco 2816 O.Y ⌊O.L ^ O.A₀⌋₊ N Ξ ^ 2) with hρ2
  have hρ0 : 0 ≤ ρ2 := by positivity
  set n : ℝ := (O.nA + 1 : ℝ) ^ O.J.card with hn
  have hn0 : 0 < n := by positivity
  have hm : ∀ s : O.SM Dd B, 0 ≤ O.medM s.1 := fun s => (medM_pos HS hV s).le
  set F : (O.J → Fin (O.nA + 1)) → O.SM Dd B → ℂ := fun l s =>
    ∑ s', (O.kerEnl Dd l s.1 s'.1 *
      (if ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i) then 1 else 0)) * u s' with hF
  -- (1) a forma de opK
  have hop : ∀ s, opK (fun s c s' => O.kLimpo Dd s c s') u s =
      ∑ l : O.J → Fin (O.nA + 1), ((1 / n : ℝ) : ℂ) * F l s := by
    intro s
    unfold opK
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [Finset.sum_eq_single (∅ : Finset O.J)]
    · simp only [hF]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      have e := limpo_eq_enl l s s'
      have hnC : ((O.nA + 1 : ℂ) ^ O.J.card) ≠ 0 := by
        have : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
        simpa [hn] using this
      have h2 : O.kLimpo Dd s (l, ∅) s' = ((1 / n : ℝ) : ℂ) * (O.kerEnl Dd l s.1 s'.1 *
          (if ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i) then 1 else 0)) := by
        rw [← e, hn]
        push_cast
        field_simp
      rw [h2]; ring
    · intro S _ hS
      refine Finset.sum_eq_zero (fun s' _ => ?_)
      simp only [kLimpo]
      rw [if_neg (fun h => hS h.1)]; ring
    · intro h; exact absurd (Finset.mem_univ _) h
  -- (3) cada posição
  have hcada : ∀ l : O.J → Fin (O.nA + 1),
      ∑ s : O.SM Dd B, O.medM s.1 * ‖F l s‖ ^ 2 ≤
        4 ^ O.J.card * ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2 := by
    intro l
    have hK := norma_enl H HS hV hD hDYM hY1 hN hΞ hδ l (B := B)
    have hie : ∀ s, F l s = ∑ I : Finset O.J, (-1 : ℂ) ^ I.card *
        ∑ s', (O.kerEnl Dd l s.1 s'.1 *
          (if (fun i => if i ∈ I then s.1.2.1 i (l i) else 0) =
              (fun i => if i ∈ I then s'.1.2.1 i (l i) else 0) then 1 else 0)) * u s' := by
      intro s
      simp only [hF]
      have e : ∀ s', (O.kerEnl Dd l s.1 s'.1 *
          (if ∀ i : O.J, s'.1.2.1 i (l i) ≠ s.1.2.1 i (l i) then 1 else 0)) * u s' =
          ∑ I : Finset O.J, (-1 : ℂ) ^ I.card * ((O.kerEnl Dd l s.1 s'.1 *
            (if (fun i => if i ∈ I then s.1.2.1 i (l i) else 0) =
              (fun i => if i ∈ I then s'.1.2.1 i (l i) else 0) then 1 else 0)) * u s') := by
        intro s'
        rw [incl_excl_ne (fun i => s'.1.2.1 i (l i)) (fun i => s.1.2.1 i (l i)), Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl (fun I _ => ?_)
        ring
      rw [Finset.sum_congr rfl (fun s' _ => e s'), Finset.sum_comm]
      refine Finset.sum_congr rfl (fun I _ => ?_)
      rw [Finset.mul_sum]
    simp_rw [hie]
    have hcs := norma2_soma_le (fun s : O.SM Dd B => O.medM s.1) hm (Finset.univ : Finset (Finset O.J))
      (fun I s => (-1 : ℂ) ^ I.card * ∑ s', (O.kerEnl Dd l s.1 s'.1 *
          (if (fun i => if i ∈ I then s.1.2.1 i (l i) else 0) =
              (fun i => if i ∈ I then s'.1.2.1 i (l i) else 0) then 1 else 0)) * u s')
    refine hcs.trans ?_
    have hI : ∀ I : Finset O.J, ∑ s : O.SM Dd B, O.medM s.1 * ‖(-1 : ℂ) ^ I.card *
        ∑ s', (O.kerEnl Dd l s.1 s'.1 *
          (if (fun i => if i ∈ I then s.1.2.1 i (l i) else 0) =
              (fun i => if i ∈ I then s'.1.2.1 i (l i) else 0) then 1 else 0)) * u s'‖ ^ 2 ≤
        ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2 := by
      intro I
      simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
      exact acoplamento (fun s : O.SM Dd B => O.medM s.1) hm (fun s s' => O.kerEnl Dd l s.1 s'.1)
        hK hρ0 (fun s => fun i => if i ∈ I then s.1.2.1 i (l i) else 0)
        (fun s' => fun i => if i ∈ I then s'.1.2.1 i (l i) else 0) u
    calc ((Finset.univ : Finset (Finset O.J)).card : ℝ) * ∑ I : Finset O.J,
          ∑ s : O.SM Dd B, O.medM s.1 * ‖(-1 : ℂ) ^ I.card * ∑ s', (O.kerEnl Dd l s.1 s'.1 *
            (if (fun i => if i ∈ I then s.1.2.1 i (l i) else 0) =
              (fun i => if i ∈ I then s'.1.2.1 i (l i) else 0) then 1 else 0)) * u s'‖ ^ 2
        ≤ ((Finset.univ : Finset (Finset O.J)).card : ℝ) *
            ∑ _I : Finset O.J, ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun I _ => hI I)) (by positivity)
      _ = 4 ^ O.J.card * ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, Fintype.card_coe,
            nsmul_eq_mul]
          push_cast
          rw [show (4 : ℝ) ^ O.J.card = (2 : ℝ) ^ O.J.card * 2 ^ O.J.card by
            rw [← mul_pow]; norm_num]
          ring
  -- (2) a média nas posições
  unfold norma2
  simp_rw [hop]
  have hcs := norma2_soma_le (fun s : O.SM Dd B => O.medM s.1) hm
    (Finset.univ : Finset (O.J → Fin (O.nA + 1))) (fun l s => ((1 / n : ℝ) : ℂ) * F l s)
  refine hcs.trans ?_
  have hcard : ((Finset.univ : Finset (O.J → Fin (O.nA + 1))).card : ℝ) = n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hn]
    push_cast; ring
  rw [hcard]
  have hl : ∀ l : O.J → Fin (O.nA + 1), ∑ s : O.SM Dd B, O.medM s.1 *
      ‖((1 / n : ℝ) : ℂ) * F l s‖ ^ 2 ≤
      (1 / n) ^ 2 * (4 ^ O.J.card * ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2) := by
    intro l
    have e : ∀ s : O.SM Dd B, O.medM s.1 * ‖((1 / n : ℝ) : ℂ) * F l s‖ ^ 2 =
        (1 / n) ^ 2 * (O.medM s.1 * ‖F l s‖ ^ 2) := by
      intro s
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    simp_rw [e]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcada l) (by positivity)
  calc n * ∑ l : O.J → Fin (O.nA + 1), ∑ s : O.SM Dd B, O.medM s.1 *
        ‖((1 / n : ℝ) : ℂ) * F l s‖ ^ 2
      ≤ n * ∑ _l : O.J → Fin (O.nA + 1),
          (1 / n) ^ 2 * (4 ^ O.J.card * ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun l _ => hl l)) hn0.le
    _ = 4 ^ O.J.card * ρ2 * ∑ s : O.SM Dd B, O.medM s.1 * ‖u s‖ ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hc2 : ((Fintype.card (O.J → Fin (O.nA + 1)) : ℕ) : ℝ) = n := by
          rw [← hcard, Finset.card_univ]
        rw [hc2]
        field_simp

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.acoplamento
#print axioms H1Lichtman.DadosOp.limpo_eq_enl
#print axioms H1Lichtman.DadosOp.norma_limpa
