/-
# Os registros de uma história com memória e a distinção   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13–14/12/2026: "continue até terminar". Item (c) da etapa 1.3: a bijeção passeios ↔ histórias com
  memória; aqui a ligação entre os endereços do momento (valH) e o passeio abstrato da história.

DEFINIÇÕES
  mkA N op pos = o endereço da operação op na posição pos;  passeioH F G = o passeio abstrato da
  história (F, G);  Sh G k = o conjunto guardado no passo k.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `valH_op_succ`, `valH_op_zero`, `opE_mkA`, `posE_mkA` : endereços e valores.
  * `memH` : com memória inicial vazia e transições memNova, a memória da história é memG (Sh G).
  * `valH_inic`, `valH_nasc`, `valH_some` : os valores registrados (entradas iniciais e nascimentos).
  * `distAbs_de_distintos`, `distintos_de_distAbs` : distintos (valH) ⟺ distAbs (Sh G).

HIPÓTESES (não provadas aqui)
  * compatibilidade em cada passo, memória inicial vazia, transições memNova; `HipSup` onde indicado.

DE ONDE VÊM AS HIPÓTESES
  * São as condições de uma história de peso não nulo (transM, ini).
-/
import H13Vidas
import H13Passeio
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

theorem valH_op_succ {σ Ch : Type*} {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch) (a : Fin n)
    (m : ℕ) (hm : op a = m + 1) (hmN : m < N) :
    valH op vI vA f g a = vA a (f ⟨m, by omega⟩) (g ⟨m, hmN⟩) (f ⟨m + 1, by omega⟩) := by
  unfold valH
  rw [dif_neg (by omega), dif_pos (by omega)]
  have e1 : (⟨op a - 1, by omega⟩ : Fin (N + 1)) = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
  have e2 : (⟨op a - 1, by omega⟩ : Fin N) = ⟨m, hmN⟩ := Fin.ext (by simp; omega)
  have e3 : (⟨op a, by omega⟩ : Fin (N + 1)) = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
  rw [e1, e2, e3]

theorem valH_op_zero {σ Ch : Type*} {n N : ℕ} (op : Fin n → ℕ) (vI : Fin n → σ → Option ℕ)
    (vA : Fin n → σ → Ch → σ → Option ℕ) (f : Fin (N + 1) → σ) (g : Fin N → Ch) (a : Fin n)
    (h : op a = 0) : valH op vI vA f g a = vI a (f 0) := by
  unfold valH
  rw [dif_pos h]

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Endereços -/

/-- O endereço da operação `op` na posição `pos`. -/
noncomputable def mkA (N op : ℕ) (hop : op ≤ N) (pos : O.J × Fin (O.nA + 1)) : Fin ((N + 1) * O.K0) :=
  ⟨op * O.K0 + (O.posEq pos : ℕ), by
    have h1 := (O.posEq pos).2
    calc op * O.K0 + (O.posEq pos : ℕ) < op * O.K0 + O.K0 := by omega
      _ = (op + 1) * O.K0 := by ring
      _ ≤ (N + 1) * O.K0 := Nat.mul_le_mul_right _ (by omega)⟩

theorem opE_mkA (N op : ℕ) (hop : op ≤ N) (pos : O.J × Fin (O.nA + 1)) :
    O.opE N (O.mkA N op hop pos) = op := by
  unfold opE mkA
  simp only
  have h1 := (O.posEq pos).2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < O.K0), Nat.div_eq_of_lt h1, zero_add]

theorem posE_mkA (N op : ℕ) (hop : op ≤ N) (pos : O.J × Fin (O.nA + 1)) :
    O.posE N (O.mkA N op hop pos) = pos := by
  apply O.posEq.injective
  unfold posE
  rw [Equiv.apply_symm_apply]
  apply Fin.ext
  simp only [mkA]
  have h1 := (O.posEq pos).2
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]

/-! ## 2. O passeio de uma história com memória -/

/-- O passeio abstrato de uma história com memória. -/
noncomputable def passeioH {Dd : ℝ} {B N : ℕ} (F : Fin (N + 1) → O.SM Dd B) (G : Fin N → O.Escolha)
    (hcF : ∀ e : Fin N, compat (G e).1 (F e.castSucc).1.2.1 (F e.succ).1.2.1) : O.Passeio where
  N := N
  T := fun k => if h : k ≤ N then (F ⟨k, by omega⟩).1.2.1 else (F (Fin.last N)).1.2.1
  L := fun k => if h : k < N then (G ⟨k, h⟩).1 else fun _ => 0
  V := fun k => if h : k ≤ N then (F ⟨k, by omega⟩).1.1 else (F (Fin.last N)).1.1
  hT := by
    intro k hk
    simp only [dif_pos hk]
    exact (mem_SM _).1
  hc := by
    intro k hk
    simp only [dif_pos hk, dif_pos hk.le, dif_pos (show k + 1 ≤ N by omega)]
    exact hcF ⟨k, hk⟩

/-- As escolhas de guardar de uma história. -/
def Sh {N : ℕ} (G : Fin N → O.Escolha) (k : ℕ) : Finset O.J :=
  if h : k < N then (G ⟨k, h⟩).2 else ∅

section passeioH
variable {Dd : ℝ} {B N : ℕ} (F : Fin (N + 1) → O.SM Dd B) (G : Fin N → O.Escolha)
  (hcF : ∀ e : Fin N, compat (G e).1 (F e.castSucc).1.2.1 (F e.succ).1.2.1)

theorem passeioH_N : (O.passeioH F G hcF).N = N := rfl

theorem passeioH_T (k : ℕ) (hk : k ≤ N) :
    (O.passeioH F G hcF).T k = (F ⟨k, by omega⟩).1.2.1 := by
  simp only [passeioH, dif_pos hk]

theorem passeioH_L (k : ℕ) (hk : k < N) : (O.passeioH F G hcF).L k = (G ⟨k, hk⟩).1 := by
  simp only [passeioH, dif_pos hk]

theorem passeioH_V (k : ℕ) (hk : k ≤ N) :
    (O.passeioH F G hcF).V k = (F ⟨k, by omega⟩).1.1 := by
  simp only [passeioH, dif_pos hk]

theorem passeioH_arr (k : ℕ) (hk : k < N) (i : O.J) :
    (O.passeioH F G hcF).arr k i = (F ⟨k + 1, by omega⟩).1.2.1 i ((G ⟨k, hk⟩).1 i) := by
  unfold Passeio.arr
  rw [passeioH_T F G hcF (k + 1) (by omega), passeioH_L F G hcF k hk]

/-- **A memória da história é a memória gerada** pelas suas escolhas. -/
theorem memH (h0 : (F 0).1.2.2 = ∅)
    (hm : ∀ e : Fin N, (F e.succ).1.2.2 = O.memNova (F e.castSucc).1.2.2 (G e)
      (F e.castSucc).1.1 (F e.castSucc).1.2.1 (F e.succ).1.2.1) :
    ∀ k (hk : k ≤ N), (F ⟨k, by omega⟩).1.2.2 = (O.passeioH F G hcF).memG (Sh G) k := by
  intro k
  induction k with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hk
    rw [Passeio.memG_succ, ← ih (by omega), passeioH_L F G hcF m (by omega),
      passeioH_V F G hcF m (by omega), passeioH_T F G hcF m (by omega),
      passeioH_T F G hcF (m + 1) hk]
    have hS : Sh G m = (G ⟨m, by omega⟩).2 := by unfold Sh; rw [dif_pos (by omega)]
    rw [hS]
    exact hm ⟨m, by omega⟩

end passeioH

/-! ## 3. Os registros da história e a distinção -/

section distincao
variable {Dd : ℝ} {B N : ℕ} (F : Fin (N + 1) → O.SM Dd B) (G : Fin N → O.Escolha)
  (hcF : ∀ e : Fin N, compat (G e).1 (F e.castSucc).1.2.1 (F e.succ).1.2.1)
  (h0 : (F 0).1.2.2 = ∅)
  (hm : ∀ e : Fin N, (F e.succ).1.2.2 = O.memNova (F e.castSucc).1.2.2 (G e)
      (F e.castSucc).1.1 (F e.castSucc).1.2.1 (F e.succ).1.2.1)

theorem valH_inic (i : O.J) (j : Fin (O.nA + 1)) :
    valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G (O.mkA N 0 (Nat.zero_le _) (i, j)) =
      some ((O.passeioH F G hcF).T 0 i j) := by
  rw [valH_op_zero _ _ _ F G _ (opE_mkA N 0 _ (i, j))]
  unfold vIni
  rw [posE_mkA, passeioH_T F G hcF 0 (Nat.zero_le _)]
  rfl

include h0 hm in
open Classical in
theorem valH_nasc (k : ℕ) (hk : k < N) (i : O.J) :
    valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G (O.mkA N (k + 1) (by omega) (i, 0)) =
      if (O.passeioH F G hcF).pend (Sh G) k ((O.passeioH F G hcF).arr k i) then none
      else some ((O.passeioH F G hcF).arr k i) := by
  rw [valH_op_succ _ _ _ F G _ k (opE_mkA N (k + 1) (by omega) (i, 0)) hk]
  unfold vAr Passeio.pend
  rw [posE_mkA, passeioH_arr F G hcF k hk i, ← memH F G hcF h0 hm k hk.le]
  simp

include h0 hm in
open Classical in
theorem valH_some (a : Fin ((N + 1) * O.K0)) (p : ℕ)
    (h : valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G a = some p) :
    (O.opE N a = 0 ∧ (O.passeioH F G hcF).T 0 (O.posE N a).1 (O.posE N a).2 = p) ∨
    (∃ k, ∃ hk : k < N, O.opE N a = k + 1 ∧ (O.posE N a).2 = 0 ∧
      ¬ (O.passeioH F G hcF).pend (Sh G) k ((O.passeioH F G hcF).arr k (O.posE N a).1) ∧
      (O.passeioH F G hcF).arr k (O.posE N a).1 = p) := by
  rcases Nat.eq_zero_or_pos (O.opE N a) with ha0 | hapos
  · left
    refine ⟨ha0, ?_⟩
    rw [valH_op_zero _ _ _ F G a ha0] at h
    unfold vIni at h
    rw [passeioH_T F G hcF 0 (Nat.zero_le _)]
    exact Option.some.inj h
  · right
    have hle := opE_le N a
    obtain ⟨k, hk⟩ : ∃ k, O.opE N a = k + 1 := ⟨O.opE N a - 1, by omega⟩
    have hkN : k < N := by omega
    rw [valH_op_succ _ _ _ F G a k hk hkN] at h
    unfold vAr at h
    split_ifs at h with hpos hpend
    have hp := Option.some.inj h
    refine ⟨k, hkN, hk, hpos, ?_, ?_⟩
    · unfold Passeio.pend
      rw [passeioH_arr F G hcF k hkN, ← memH F G hcF h0 hm k hkN.le]
      exact hpend
    · rw [passeioH_arr F G hcF k hkN]; exact hp

theorem mkA_ne {k k' : ℕ} (h1 : k ≤ N) (h2 : k' ≤ N) (hne : k ≠ k')
    (pos pos' : O.J × Fin (O.nA + 1)) : O.mkA N k h1 pos ≠ O.mkA N k' h2 pos' := by
  intro hab
  have := congrArg (O.opE N) hab
  rw [opE_mkA, opE_mkA] at this
  exact hne this

include h0 hm in
open Classical in
/-- **Registros distintos ⟹ `distAbs`.** -/
theorem distAbs_de_distintos
    (hdist : distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G)) :
    (O.passeioH F G hcF).distAbs (Sh G) := by
  intro k hk i hnp
  have hkN : k < N := hk
  have hva : valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G
      (O.mkA N (k + 1) (by omega) (i, 0)) = some ((O.passeioH F G hcF).arr k i) := by
    rw [valH_nasc F G hcF h0 hm k hk i, if_neg hnp]
  refine ⟨fun i' j' heq => ?_, fun k₂ hk₂ i' hnp₂ heq => ?_⟩
  · have hvb := valH_inic F G hcF i' j'
    exact hdist _ _ (mkA_ne (by omega) (Nat.zero_le _) (by omega) _ _) _ hva
      (by rw [hvb, ← heq])
  · have hvb : valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G
        (O.mkA N (k₂ + 1) (by omega) (i', 0)) = some ((O.passeioH F G hcF).arr k₂ i') := by
      rw [valH_nasc F G hcF h0 hm k₂ (by omega) i', if_neg hnp₂]
    exact hdist (O.mkA N (k + 1) (by omega) (i, 0)) (O.mkA N (k₂ + 1) (by omega) (i', 0))
      (mkA_ne (by omega) (by omega) (by omega) _ _) _ hva (by rw [hvb, heq])

include h0 hm in
open Classical in
/-- **`distAbs` ⟹ registros distintos.** -/
theorem distintos_de_distAbs (HS : O.HipSup) (hd : (O.passeioH F G hcF).distAbs (Sh G)) :
    distintos (valH (O.opE N) (O.vIni Dd B N) (O.vAr Dd B N) F G) := by
  intro a b hab p ha hb
  rcases valH_some F G hcF h0 hm a p ha with ⟨ha0, hav⟩ | ⟨k, hk, hak, _, hnp, hav⟩ <;>
  rcases valH_some F G hcF h0 hm b p hb with ⟨hb0, hbv⟩ | ⟨k', hk', hbk, _, hnp', hbv⟩
  · rw [valH_op_zero _ _ _ F G a ha0] at ha
    rw [valH_op_zero _ _ _ F G b hb0] at hb
    exact distI HS a b hab ha0 hb0 (F 0) p ha hb
  · exact (hd k' hk' _ hnp').1 _ _ (by rw [hbv, ← hav])
  · exact (hd k hk _ hnp).1 _ _ (by rw [hav, ← hbv])
  · rcases lt_trichotomy k k' with hlt | heq | hgt
    · exact (hd k' hk' _ hnp').2 k hlt _ hnp (by rw [hav, hbv])
    · subst heq
      rw [valH_op_succ _ _ _ F G a k hak hk] at ha
      rw [valH_op_succ _ _ _ F G b k hbk hk] at hb
      exact distA HS a b hab (by rw [hak, hbk]) _ _ _ p ha hb
    · exact (hd k hk _ hnp).2 k' hgt _ hnp' (by rw [hbv, hav])

end distincao

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.posE_mkA
#print axioms H1Lichtman.DadosOp.memH
#print axioms H1Lichtman.DadosOp.distAbs_de_distintos
#print axioms H1Lichtman.DadosOp.distintos_de_distAbs
