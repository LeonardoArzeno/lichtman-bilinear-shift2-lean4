/-
# As vidas dos primos num passeio   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Item (c) da etapa 1.3: a bijeção passeios ↔ histórias com
  memória (Lichtman §11: guardar ⟺ o primo volta). Aqui a parte combinatória, num passeio abstrato.

DEFINIÇÕES
  Passeio = tuplas T_k, posições L_k, vetores V_k (k ≤ N) com transições compatíveis.
  arr k i / dep k i = o primo que chega / sai no intervalo i no passo k;  pres k i p = p na linha i em k.
  memG S k = a memória gerada por memNova a partir de ∅ com as escolhas S;  pend S k p = p guardado em k.
  Scan k = os intervalos cujo primo que sai em k volta depois (a escolha canônica).
  distAbs S = cada nascimento difere das entradas iniciais e dos nascimentos anteriores.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `pres_succ` : a linha muda só na posição que sai.
  * `ultima_saida`, `ausente` : a última saída antes de uma ausência; a ausência até a próxima chegada.
  * `mem_memG` : q guardado em k ⟺ guardado num passo k₀ < k e o primo não chegou em (k₀, k).
  * `card_memG` (|memória| ≤ k·|J|), `memG_fora`, `memG_unico` (consistência).
  * `memG_Scan_N` : a memória canônica esvazia no fim.
  * `registro` : todo primo presente tem um registro anterior (inicial ou nascimento).
  * `distAbs_Scan` : na escolha canônica os registros são distintos.
  * `S_eq_Scan` : memória vazia no fim e registros distintos ⟹ S = escolha canônica.

HIPÓTESES (não provadas aqui)
  * `HipSup` (intervalos disjuntos) onde indicado.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman (3.1).
-/
import H13NormaAssinada
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

/-- Um passeio abstrato: tuplas, posições e vetores indexados pelo tempo, com transições compatíveis. -/
structure Passeio (O : DadosOp) where
  N : ℕ
  T : ℕ → (O.J → Fin (O.nA + 1) → ℕ)
  L : ℕ → (O.J → Fin (O.nA + 1))
  V : ℕ → ℕ × ℕ
  hT : ∀ k ≤ N, T k ∈ O.Tup (O.nA + 1)
  hc : ∀ k < N, compat (L k) (T k) (T (k + 1))

variable {O : DadosOp}

theorem int_unico (HS : O.HipSup) {i i' : O.J} {p : ℕ} (h : p ∈ Pint O.α O.x i)
    (h' : p ∈ Pint O.α O.x i') : i = i' := by
  by_contra hne
  have hd := Pint_disjoint (α := O.α) HS.hx (HS.hJ1 i i.2) (HS.hJ1 i' i'.2)
    (fun e => hne (Subtype.ext e))
  exact Finset.disjoint_left.mp hd h h'

namespace Passeio

variable (W : O.Passeio)

/-- O primo que chega no intervalo `i` no passo `k`. -/
def arr (k : ℕ) (i : O.J) : ℕ := W.T (k + 1) i (W.L k i)

/-- O primo que sai do intervalo `i` no passo `k`. -/
def dep (k : ℕ) (i : O.J) : ℕ := W.T k i (W.L k i)

/-- `p` está na linha `i` da tupla no tempo `k`. -/
def pres (k : ℕ) (i : O.J) (p : ℕ) : Prop := ∃ j, W.T k i j = p

theorem pres_int {k : ℕ} (hk : k ≤ W.N) {i : O.J} {p : ℕ} (h : W.pres k i p) :
    p ∈ Pint O.α O.x i := by
  obtain ⟨j, rfl⟩ := h
  exact (mem_Tup.mp (W.hT k hk) i).1 j

theorem dep_int {k : ℕ} (hk : k < W.N) (i : O.J) : W.dep k i ∈ Pint O.α O.x i :=
  (mem_Tup.mp (W.hT k hk.le) i).1 _

theorem arr_int {k : ℕ} (hk : k < W.N) (i : O.J) : W.arr k i ∈ Pint O.α O.x i :=
  (mem_Tup.mp (W.hT (k + 1) hk) i).1 _

theorem arr_ne_dep {k : ℕ} (hk : k < W.N) (i : O.J) : W.arr k i ≠ W.dep k i :=
  (W.hc k hk).2 i (W.L k i)

/-- **A linha muda só na posição que sai.** -/
theorem pres_succ {k : ℕ} (hk : k < W.N) (i : O.J) (p : ℕ) :
    W.pres (k + 1) i p ↔ (W.pres k i p ∧ p ≠ W.dep k i) ∨ p = W.arr k i := by
  have hc := W.hc k hk
  have hinj := (mem_Tup.mp (W.hT k hk.le) i).2
  have hkeep : ∀ j', j' ≠ W.L k i → W.T (k + 1) i j' = W.T k i j' := by
    intro j' hj'
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hj'
    have := congrFun (congrFun hc.1 i) j
    simpa [dPos, Fin.removeNth] using this
  constructor
  · rintro ⟨j', hj'⟩
    by_cases hjl : j' = W.L k i
    · right; rw [← hj', hjl]; rfl
    · left
      refine ⟨⟨j', by rw [← hkeep j' hjl]; exact hj'⟩, ?_⟩
      intro hpd
      apply hjl
      apply hinj
      rw [← hkeep j' hjl, hj', hpd]; rfl
  · rintro (⟨⟨j', hj'⟩, hne⟩ | h)
    · have hjl : j' ≠ W.L k i := by
        intro h; apply hne; rw [← hj', h]; rfl
      exact ⟨j', by rw [hkeep j' hjl]; exact hj'⟩
    · exact ⟨W.L k i, h.symm⟩

theorem nao_pres_arr {k : ℕ} (hk : k < W.N) (i : O.J) : ¬ W.pres k i (W.arr k i) := by
  rintro ⟨j, hj⟩
  exact (W.hc k hk).2 i j hj.symm

/-- **A última saída**: se `p` está na linha `i` em `τ₁` e não está em `τ₂`, houve uma última saída
`k₀ ∈ [τ₁, τ₂)` depois da qual `p` não chegou antes de `τ₂`. -/
theorem ultima_saida {τ₁ : ℕ} {i : O.J} {p : ℕ} (h₁ : W.pres τ₁ i p) :
    ∀ τ₂, τ₁ ≤ τ₂ → τ₂ ≤ W.N → ¬ W.pres τ₂ i p →
      ∃ k₀, τ₁ ≤ k₀ ∧ k₀ < τ₂ ∧ W.dep k₀ i = p ∧ ∀ k₁, k₀ < k₁ → k₁ < τ₂ → W.arr k₁ i ≠ p := by
  intro τ₂
  induction τ₂ with
  | zero =>
    intro h0 _ hn
    have : τ₁ = 0 := by omega
    subst this; exact absurd h₁ hn
  | succ m ih =>
    intro hle hN hn
    rcases Nat.lt_or_ge m τ₁ with hlt | hge
    · have : τ₁ = m + 1 := by omega
      subst this; exact absurd h₁ hn
    · have hm : m < W.N := by omega
      by_cases hp : W.pres m i p
      · have hdep : W.dep m i = p := by
          by_contra hne
          apply hn
          exact (W.pres_succ hm i p).mpr (Or.inl ⟨hp, fun h => hne h.symm⟩)
        exact ⟨m, hge, by omega, hdep, fun k₁ h1 h2 => by omega⟩
      · obtain ⟨k₀, h1, h2, h3, h4⟩ := ih hge (by omega) hp
        refine ⟨k₀, h1, by omega, h3, fun k₁ hk1 hk2 => ?_⟩
        rcases Nat.lt_or_ge k₁ m with hk | hk
        · exact h4 k₁ hk1 hk
        · have : k₁ = m := by omega
          subst this
          intro harr
          apply hn
          exact (W.pres_succ hm i p).mpr (Or.inr harr.symm)

/-- **Ausência depois da saída**: o primo que sai em `k₀` não está em nenhuma linha até chegar de novo. -/
theorem ausente (HS : O.HipSup) {k₀ : ℕ} {i : O.J} (hk₀ : k₀ < W.N) :
    ∀ k, k₀ < k → k ≤ W.N → (∀ k₁, k₀ < k₁ → k₁ < k → W.arr k₁ i ≠ W.dep k₀ i) →
      ∀ i', ¬ W.pres k i' (W.dep k₀ i) := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro hlt hN hna i' hp
    have hm : m < W.N := by omega
    have hii : i' = i := int_unico HS (W.pres_int hN hp) (W.dep_int hk₀ i) |>.symm ▸ rfl
    subst hii
    rcases (W.pres_succ hm i' (W.dep k₀ i')).mp hp with ⟨hpm, hne⟩ | harr
    · rcases Nat.lt_or_ge k₀ m with hk | hk
      · exact ih hk hm.le (fun k₁ h1 h2 => hna k₁ h1 (by omega)) i' hpm
      · have : m = k₀ := by omega
        subst this
        exact hne rfl
    · rcases Nat.lt_or_ge k₀ m with hk | hk
      · exact hna m hk (by omega) harr.symm
      · have : m = k₀ := by omega
        subst this
        exact W.arr_ne_dep hm i' harr.symm

/-! ## A memória gerada por escolhas `S` -/

/-- A memória gerada por `memNova` a partir de `∅` com as escolhas `S k`. -/
noncomputable def memG (S : ℕ → Finset O.J) : ℕ → Finset (ℕ × ℕ)
  | 0 => ∅
  | k + 1 => O.memNova (memG S k) (W.L k, S k) (W.V k) (W.T k) (W.T (k + 1))

theorem memG_succ (S : ℕ → Finset O.J) (k : ℕ) :
    W.memG S (k + 1) = O.memNova (W.memG S k) (W.L k, S k) (W.V k) (W.T k) (W.T (k + 1)) := rfl

theorem mem_memG_succ (S : ℕ → Finset O.J) (k : ℕ) (q : ℕ × ℕ) :
    q ∈ W.memG S (k + 1) ↔ (q ∈ W.memG S k ∧ ∀ i, q.1 ≠ W.arr k i) ∨
      ∃ i ∈ S k, q = (W.dep k i, linP (W.dep k i) (W.V k)) := by
  rw [memG_succ]
  unfold memNova
  rw [Finset.mem_union, Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨i, hi, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨i, hi, rfl⟩

/-- **A vida de um par guardado**: guardado num passo `k₀ < k` e o primo não chegou em `(k₀, k)`. -/
theorem mem_memG (S : ℕ → Finset O.J) :
    ∀ k (q : ℕ × ℕ), q ∈ W.memG S k ↔ ∃ k₀ < k, ∃ i ∈ S k₀,
      q = (W.dep k₀ i, linP (W.dep k₀ i) (W.V k₀)) ∧
      ∀ k₁, k₀ < k₁ → k₁ < k → ∀ i', q.1 ≠ W.arr k₁ i' := by
  intro k
  induction k with
  | zero =>
    intro q
    constructor
    · intro h; exact absurd h (Finset.notMem_empty q)
    · rintro ⟨k₀, hk₀, -⟩; omega
  | succ m ih =>
    intro q
    rw [W.mem_memG_succ S m q]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨i, hi, rfl⟩)
      · obtain ⟨k₀, hk₀, i, hi, hq, hna⟩ := (ih q).mp h1
        refine ⟨k₀, by omega, i, hi, hq, fun k₁ h1' h2' i' => ?_⟩
        rcases Nat.lt_or_ge k₁ m with hk | hk
        · exact hna k₁ h1' hk i'
        · have : k₁ = m := by omega
          subst this; exact h2 i'
      · exact ⟨m, by omega, i, hi, rfl, fun k₁ h1 h2 => by omega⟩
    · rintro ⟨k₀, hk₀, i, hi, hq, hna⟩
      rcases Nat.lt_or_ge k₀ m with hk | hk
      · left
        refine ⟨(ih q).mpr ⟨k₀, hk, i, hi, hq, fun k₁ h1 h2 => hna k₁ h1 (by omega)⟩,
          fun i' => hna m hk (by omega) i'⟩
      · right
        have : k₀ = m := by omega
        subst this
        exact ⟨i, hi, hq⟩

/-- Pendente: há um par guardado com o primo `p`. -/
def pend (S : ℕ → Finset O.J) (k : ℕ) (p : ℕ) : Prop := ∃ ℓ, (p, ℓ) ∈ W.memG S k

theorem pend_iff (S : ℕ → Finset O.J) (k p : ℕ) :
    W.pend S k p ↔ ∃ k₀ < k, ∃ i ∈ S k₀, W.dep k₀ i = p ∧
      ∀ k₁, k₀ < k₁ → k₁ < k → ∀ i', p ≠ W.arr k₁ i' := by
  unfold pend
  constructor
  · rintro ⟨ℓ, hℓ⟩
    obtain ⟨k₀, hk₀, i, hi, hq, hna⟩ := (W.mem_memG S k (p, ℓ)).mp hℓ
    have h1 : W.dep k₀ i = p := (congrArg Prod.fst hq).symm
    exact ⟨k₀, hk₀, i, hi, h1, hna⟩
  · rintro ⟨k₀, hk₀, i, hi, hp, hna⟩
    refine ⟨linP (W.dep k₀ i) (W.V k₀), (W.mem_memG S k _).mpr ⟨k₀, hk₀, i, hi, ?_, hna⟩⟩
    rw [hp]

/-- Tamanho da memória. -/
theorem card_memG (S : ℕ → Finset O.J) : ∀ k, (W.memG S k).card ≤ k * O.J.card := by
  intro k
  induction k with
  | zero => simp [memG]
  | succ m ih =>
    rw [memG_succ]
    unfold memNova
    calc (Finset.filter _ (W.memG S m) ∪ Finset.image _ (W.L m, S m).2).card
        ≤ (Finset.filter _ (W.memG S m)).card + (Finset.image _ (W.L m, S m).2).card :=
          Finset.card_union_le _ _
      _ ≤ (W.memG S m).card + (S m).card :=
          add_le_add (Finset.card_filter_le _ _) Finset.card_image_le
      _ ≤ m * O.J.card + O.J.card := by
          have : (S m).card ≤ O.J.card := by
            calc (S m).card ≤ (Finset.univ : Finset O.J).card := Finset.card_le_univ _
              _ = O.J.card := by rw [Finset.card_univ, Fintype.card_coe]
          omega
      _ = (m + 1) * O.J.card := by ring

/-- **Consistência (1)**: um primo guardado não está na tupla. -/
theorem memG_fora (HS : O.HipSup) (S : ℕ → Finset O.J) {k : ℕ} (hk : k ≤ W.N) {q : ℕ × ℕ}
    (hq : q ∈ W.memG S k) : ∀ i j, q.1 ≠ W.T k i j := by
  intro i' j heq
  obtain ⟨k₀, hk₀, i, _, hq', hna⟩ := (W.mem_memG S k q).mp hq
  have h1 : q.1 = W.dep k₀ i := congrArg Prod.fst hq'
  apply W.ausente HS (k₀ := k₀) (i := i) (by omega) k hk₀ hk
    (fun k₁ h1' h2' harr => hna k₁ h1' h2' i (by rw [h1]; exact harr.symm)) i'
  exact ⟨j, by rw [← heq, h1]⟩

/-- **Consistência (2)**: uma só reta por primo guardado. -/
theorem memG_unico (HS : O.HipSup) (S : ℕ → Finset O.J) {k : ℕ} (hk : k ≤ W.N) {q q' : ℕ × ℕ}
    (hq : q ∈ W.memG S k) (hq' : q' ∈ W.memG S k) (h : q.1 = q'.1) : q = q' := by
  obtain ⟨k₀, hk₀, i, _, e1, hna⟩ := (W.mem_memG S k q).mp hq
  obtain ⟨k₀', hk₀', i', _, e2, hna'⟩ := (W.mem_memG S k q').mp hq'
  have h1 : q.1 = W.dep k₀ i := congrArg Prod.fst e1
  have h2 : q'.1 = W.dep k₀' i' := congrArg Prod.fst e2
  have hii : i = i' := int_unico HS (W.dep_int (k := k₀) (by omega) i)
    (by rw [← h1, h, h2]; exact W.dep_int (k := k₀') (by omega) i')
  subst hii
  rcases lt_trichotomy k₀ k₀' with hlt | heq | hgt
  · exfalso
    apply W.ausente HS (k₀ := k₀) (i := i) (by omega) k₀' hlt (by omega)
      (fun k₁ h1' h2' harr => hna k₁ h1' (by omega) i (by rw [h1]; exact harr.symm)) i
    exact ⟨W.L k₀' i, by rw [← h1, h, h2]; rfl⟩
  · subst heq; rw [e1, e2]
  · exfalso
    apply W.ausente HS (k₀ := k₀') (i := i) (by omega) k₀ hgt (by omega)
      (fun k₁ h1' h2' harr => hna' k₁ h1' (by omega) i (by rw [h2]; exact harr.symm)) i
    exact ⟨W.L k₀ i, by rw [← h2, ← h, h1]; rfl⟩

/-! ## A escolha canônica: guardar ⟺ o primo volta -/

/-- Os intervalos cujo primo que sai em `k` chega de novo depois. -/
noncomputable def Scan (k : ℕ) : Finset O.J := by
  classical exact Finset.univ.filter (fun i => ∃ k', k < k' ∧ k' < W.N ∧ W.arr k' i = W.dep k i)

theorem mem_Scan (k : ℕ) (i : O.J) :
    i ∈ W.Scan k ↔ ∃ k', k < k' ∧ k' < W.N ∧ W.arr k' i = W.dep k i := by
  classical
  unfold Scan
  simp

/-- **A memória canônica esvazia no fim.** -/
theorem memG_Scan_N : W.memG W.Scan W.N = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro q hq
  obtain ⟨k₀, hk₀, i, hi, hq', hna⟩ := (W.mem_memG W.Scan W.N q).mp hq
  obtain ⟨k', h1, h2, h3⟩ := (W.mem_Scan k₀ i).mp hi
  have : q.1 = W.dep k₀ i := congrArg Prod.fst hq'
  exact hna k' h1 h2 i (by rw [this, h3])

/-! ## Registros: cada primo presente tem um registro anterior -/

/-- **Registro**: um primo presente no tempo `m` está na tupla inicial ou nasceu num passo `< m`. -/
theorem registro (S : ℕ → Finset O.J) :
    ∀ m, m ≤ W.N → ∀ i p, W.pres m i p →
      (∃ i₀ j₀, W.T 0 i₀ j₀ = p) ∨ (∃ k < m, ∃ i₀, ¬ W.pend S k (W.arr k i₀) ∧ W.arr k i₀ = p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm i p hp
    rcases m with _ | m
    · obtain ⟨j, hj⟩ := hp
      exact Or.inl ⟨i, j, hj⟩
    · have hmN : m < W.N := by omega
      rcases (W.pres_succ hmN i p).mp hp with ⟨hpm, _⟩ | harr
      · rcases ih m (by omega) (by omega) i p hpm with h | ⟨k, hk, i₀, h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨k, by omega, i₀, h1, h2⟩
      · by_cases hpend : W.pend S m (W.arr m i)
        · obtain ⟨k₀, hk₀, i₁, _, hd, _⟩ := (W.pend_iff S m _).mp hpend
          have hpk : W.pres k₀ i₁ p := ⟨W.L k₀ i₁, by rw [harr]; exact hd⟩
          rcases ih k₀ (by omega) (by omega) i₁ p hpk with h | ⟨k, hk, i₀, h1, h2⟩
          · exact Or.inl h
          · exact Or.inr ⟨k, by omega, i₀, h1, h2⟩
        · exact Or.inr ⟨m, by omega, i, hpend, harr.symm⟩

/-! ## Distinção dos registros -/

/-- Os registros são distintos: cada nascimento difere das entradas iniciais e dos nascimentos
anteriores. -/
def distAbs (S : ℕ → Finset O.J) : Prop :=
  ∀ k < W.N, ∀ i, ¬ W.pend S k (W.arr k i) →
    (∀ i' j', W.arr k i ≠ W.T 0 i' j') ∧
    (∀ k₂ < k, ∀ i', ¬ W.pend S k₂ (W.arr k₂ i') → W.arr k₂ i' ≠ W.arr k i)

/-- **Na escolha canônica um nascimento não repete uma entrada inicial.** -/
theorem nasc_nao_inicial (HS : O.HipSup) {k : ℕ} (hk : k < W.N) (i : O.J)
    (hb : ¬ W.pend W.Scan k (W.arr k i)) (i' : O.J) (j' : Fin (O.nA + 1)) :
    W.arr k i ≠ W.T 0 i' j' := by
  intro heq
  have h0 : W.T 0 i' j' ∈ Pint O.α O.x i' := (mem_Tup.mp (W.hT 0 (Nat.zero_le _)) i').1 j'
  rw [← heq] at h0
  have hii : i = i' := int_unico HS (W.arr_int hk i) h0
  subst hii
  have hp0 : W.pres 0 i (W.arr k i) := ⟨j', heq.symm⟩
  have hnk : ¬ W.pres k i (W.arr k i) := W.nao_pres_arr hk i
  obtain ⟨k₀, -, hk₀, hd, hna⟩ := W.ultima_saida hp0 k (Nat.zero_le _) hk.le hnk
  apply hb
  rw [W.pend_iff]
  refine ⟨k₀, hk₀, i, ?_, hd, ?_⟩
  · rw [W.mem_Scan]; exact ⟨k, hk₀, hk, hd.symm⟩
  · intro k₁ h1 h2 i'' heq'
    have hii' : i = i'' := int_unico HS (W.arr_int hk i)
      (by rw [heq']; exact W.arr_int (k := k₁) (by omega) i'')
    subst hii'
    exact hna k₁ h1 h2 heq'.symm

/-- **Na escolha canônica dois nascimentos em tempos diferentes são primos diferentes.** -/
theorem nasc_distintos (HS : O.HipSup) {k k' : ℕ} (hkk : k < k') (hk' : k' < W.N) (i i' : O.J)
    (hb' : ¬ W.pend W.Scan k' (W.arr k' i')) : W.arr k i ≠ W.arr k' i' := by
  intro heq
  have hii : i = i' := int_unico HS (W.arr_int (k := k) (by omega) i)
    (by rw [heq]; exact W.arr_int hk' i')
  subst hii
  have hp1 : W.pres (k + 1) i (W.arr k i) := ⟨W.L k i, rfl⟩
  have hn : ¬ W.pres k' i (W.arr k i) := by rw [heq]; exact W.nao_pres_arr hk' i
  obtain ⟨k₀, _, hk₀, hd, hna⟩ := W.ultima_saida hp1 k' (by omega) hk'.le hn
  apply hb'
  rw [W.pend_iff]
  refine ⟨k₀, hk₀, i, ?_, by rw [hd, heq], ?_⟩
  · rw [W.mem_Scan]; exact ⟨k', hk₀, hk', by rw [hd, heq]⟩
  · intro k₁ h1 h2 i'' heq'
    have hii' : i = i'' := int_unico HS (W.arr_int hk' i)
      (by rw [heq']; exact W.arr_int (k := k₁) (by omega) i'')
    subst hii'
    exact hna k₁ h1 h2 (heq'.symm.trans heq.symm)

theorem distAbs_Scan (HS : O.HipSup) : W.distAbs W.Scan := by
  intro k hk i hb
  refine ⟨fun i' j' => W.nasc_nao_inicial HS hk i hb i' j', fun k₂ hk₂ i' _ => ?_⟩
  exact W.nasc_distintos HS hk₂ hk i' i hb

/-- **(a)** Memória vazia no fim ⟹ só se guarda o que volta. -/
theorem S_sub_Scan (HS : O.HipSup) (S : ℕ → Finset O.J) (hN : W.memG S W.N = ∅) {k : ℕ}
    (hk : k < W.N) : S k ⊆ W.Scan k := by
  intro i hi
  by_contra hns
  have hq : (W.dep k i, linP (W.dep k i) (W.V k)) ∈ W.memG S W.N := by
    rw [W.mem_memG S W.N]
    refine ⟨k, hk, i, hi, rfl, fun k₁ h1 h2 i' heq0 => ?_⟩
    have heq : W.dep k i = W.arr k₁ i' := heq0
    have hii : i = i' := int_unico HS (W.dep_int hk i)
      (by rw [heq]; exact W.arr_int (k := k₁) h2 i')
    subst hii
    exact hns ((W.mem_Scan k i).mpr ⟨k₁, h1, h2, heq.symm⟩)
  rw [hN] at hq
  exact Finset.notMem_empty _ hq

/-- **(b)** Registros distintos ⟹ guarda-se tudo o que volta. -/
theorem Scan_sub_S (HS : O.HipSup) (S : ℕ → Finset O.J) (hd : W.distAbs S) {k : ℕ}
    (hk : k < W.N) : W.Scan k ⊆ S k := by
  classical
  intro i hi
  by_contra hns
  have hex : ∃ k', k < k' ∧ k' < W.N ∧ W.arr k' i = W.dep k i := (W.mem_Scan k i).mp hi
  obtain ⟨hkk', hk'N, harr'⟩ := Nat.find_spec hex
  have hmin : ∀ k₁, k < k₁ → k₁ < Nat.find hex → W.arr k₁ i ≠ W.dep k i := by
    intro k₁ h1 h2 harr
    exact Nat.find_min hex h2 ⟨h1, by omega, harr⟩
  set k' := Nat.find hex with hk'def
  have hnp : ¬ W.pend S k' (W.arr k' i) := by
    rw [W.pend_iff]
    rintro ⟨k₀, hk₀, i₀, hi₀, hd₀, hna⟩
    have hii : i₀ = i := int_unico HS (W.dep_int (k := k₀) (by omega) i₀)
      (by rw [hd₀, harr']; exact W.dep_int hk i)
    subst i₀
    rcases lt_trichotomy k₀ k with hlt | heq | hgt
    · apply W.ausente HS (k₀ := k₀) (i := i) (by omega) k hlt hk.le
        (fun k₁ h1 h2 h3 => hna k₁ h1 (by omega) i (by rw [h3, hd₀])) i
      exact ⟨W.L k i, by show W.dep k i = W.dep k₀ i; rw [hd₀, harr']⟩
    · subst heq; exact hns hi₀
    · apply W.ausente HS (k₀ := k) (i := i) hk k₀ hgt (by omega)
        (fun k₁ h1 h2 h3 => hmin k₁ h1 (by omega) h3) i
      exact ⟨W.L k₀ i, by show W.dep k₀ i = W.dep k i; rw [hd₀, harr']⟩
  obtain ⟨hini, hant⟩ := hd k' hk'N i hnp
  have hpk : W.pres k i (W.dep k i) := ⟨W.L k i, rfl⟩
  rcases W.registro S k hk.le i (W.dep k i) hpk with ⟨i₀, j₀, h0⟩ | ⟨k₂, hk₂, i₀, hb, h2⟩
  · exact hini i₀ j₀ (by rw [harr', h0])
  · exact hant k₂ (by omega) i₀ hb (by rw [h2, harr'])

theorem S_eq_Scan (HS : O.HipSup) (S : ℕ → Finset O.J) (hN : W.memG S W.N = ∅)
    (hd : W.distAbs S) {k : ℕ} (hk : k < W.N) : S k = W.Scan k :=
  Finset.Subset.antisymm (W.S_sub_Scan HS S hN hk) (W.Scan_sub_S HS S hd hk)

end Passeio

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.Passeio.memG_unico
#print axioms H1Lichtman.DadosOp.Passeio.registro
#print axioms H1Lichtman.DadosOp.Passeio.distAbs_Scan
#print axioms H1Lichtman.DadosOp.Passeio.S_eq_Scan
