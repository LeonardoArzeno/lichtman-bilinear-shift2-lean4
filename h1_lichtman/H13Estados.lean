/-
# Estados, o vetor f e o operador T da seção 9.1 de Lichtman, com tuplas ordenadas   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "faça a etapa 1.3 em lean" e "continue a etapa 1.3". Este arquivo: as
  definições da seção 9.1 de Lichtman (arXiv 2611.28392) no deslocamento 2 — estados (9.7),
  vetor f (9.8), operador T (9.10) — e os fatos de estrutura sobre tuplas usados na ponte (9.12).

DEFINIÇÕES (O : DadosOp = Dados mais nA = número de primos auxiliares por intervalo e as escalas M, N)
  V_i = Σ_{p ∈ 𝒫_i} 1/p,  V = ∏_{i ∈ J} V_i,  w_i(p) = 1/(p·V_i).
  Tup n      : famílias t, t i : Fin n → 𝒫_i injetiva (n primos distintos ordenados por intervalo).
  prodTup t  = ∏_i ∏_l t i l.
  estados Dd : s = ((x, y), t) com x ∈ [⌈Dd·Y·M⌉, ⌊16·Dd·Y·M⌋], y ∈ [⌈N⌉, ⌊2N⌋], mdc(x, y) = 1,
               t ∈ Tup (nA+1), prodTup t | x  (a caixa B* de (9.7); c = prodTup t).
  fv s       = ν(x/c)·b(y) se x/c ∈ (u₁, v₁] e y ∈ (u₂, v₂]; 0 fora  ((9.8)).
  Para uma posição l (um índice por intervalo):
    bPos t l = (t i (l i))_i   (o primo que sai: o "b" de Lichtman),
    dPos t l = t sem a posição l   (o "d"),
    compat l t t' : t' coincide com t fora de l e os primos novos estão fora de t.
  termoT Dd l s s' = [compat, Dd ≤ d < 2Dd]·(Dd/d)/V·η(a/Y)η(b/Y)·H^min(det(v,v')/d; a, b),
       a = ∏ bPos t' l (o que chega), b = ∏ bPos t l, d = prodTup (dPos t l).
  nucleo Dd s s' = (nA+1)^{−k}·Σ_l termoT  (a média sobre os (J+1)^k divisores b | c de (9.10)).
  Pair Dd = Σ_{s, s'} f(s)·nucleo(s, s')·f(s').

O QUE ESTÁ PROVADO
  * `prodTup_ins`, `prodTup_split` : prodTup (ins l g dt) = ∏g·prodTup dt.
  * `ins_mem_Tup` : ins l g dt ∈ Tup (n+1) ⟺ dt ∈ Tup n, g ∈ 𝒜 e g i fora de dt i.
  * `dPos_mem_Tup`, `bPos_mem_Afam`, `ins_bPos_dPos`, `bPos_ins`, `dPos_ins`, `ins_inj`.
  * `compat_ins` : compat l (ins l g dt) (ins l f dt) ⟺ f i ≠ g i e f i fora de dt i.
  * `detN_conf` : det((g·d·m, s), (f·d·r, n)) = d·(g·mn − f·rs).

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * são as condições de Lichtman (3.1) e (9.5)–(9.10).
-/
import H13Tuplas
import H1Cotas
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-- O produto de uma família de tuplas. -/
def prodTup {J : Finset ℕ} {n : ℕ} (t : J → Fin n → ℕ) : ℕ := ∏ i, ∏ l, t i l

/-- O primo da posição `l i` em cada intervalo (o `b` que sai). -/
def bPos {J : Finset ℕ} {n : ℕ} (t : J → Fin (n + 1) → ℕ) (l : J → Fin (n + 1)) : J → ℕ :=
  fun i => t i (l i)

/-- A tupla sem a posição `l` (o `d`). -/
def dPos {J : Finset ℕ} {n : ℕ} (t : J → Fin (n + 1) → ℕ) (l : J → Fin (n + 1)) :
    J → Fin n → ℕ := fun i => Fin.removeNth (l i) (t i)

/-- Inserção de `g i` na posição `l i` de `dt i`. -/
def ins {J : Finset ℕ} {n : ℕ} (l : J → Fin (n + 1)) (g : J → ℕ) (dt : J → Fin n → ℕ) :
    J → Fin (n + 1) → ℕ := fun i => Fin.insertNth (l i) (g i) (dt i)

/-- Compatibilidade de uma transição na posição `l`. -/
def compat {J : Finset ℕ} {n : ℕ} (l : J → Fin (n + 1)) (t t' : J → Fin (n + 1) → ℕ) : Prop :=
  dPos t' l = dPos t l ∧ ∀ i j, t' i (l i) ≠ t i j

/-- `det(v, v') = x y' − y x'`. -/
def detN (v v' : ℕ × ℕ) : ℤ := (v.1 : ℤ) * v'.2 - (v.2 : ℤ) * v'.1

section Tuplas

variable {J : Finset ℕ} {n : ℕ}

theorem ins_apply_same (l : J → Fin (n + 1)) (g : J → ℕ) (dt : J → Fin n → ℕ) (i : J) :
    ins l g dt i (l i) = g i :=
  Fin.insertNth_apply_same (α := fun _ => ℕ) (l i) (g i) (dt i)

theorem ins_apply_succAbove (l : J → Fin (n + 1)) (g : J → ℕ) (dt : J → Fin n → ℕ) (i : J)
    (j : Fin n) : ins l g dt i ((l i).succAbove j) = dt i j :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℕ) (l i) (g i) (dt i) j

theorem bPos_ins (l : J → Fin (n + 1)) (g : J → ℕ) (dt : J → Fin n → ℕ) :
    bPos (ins l g dt) l = g := by
  funext i; exact ins_apply_same l g dt i

theorem dPos_ins (l : J → Fin (n + 1)) (g : J → ℕ) (dt : J → Fin n → ℕ) :
    dPos (ins l g dt) l = dt := by
  funext i j; exact ins_apply_succAbove l g dt i j

theorem ins_bPos_dPos (t : J → Fin (n + 1) → ℕ) (l : J → Fin (n + 1)) :
    ins l (bPos t l) (dPos t l) = t := by
  funext i
  exact Fin.insertNth_self_removeNth (α := fun _ => ℕ) (l i) (t i)

theorem ins_inj {l : J → Fin (n + 1)} {g₁ g₂ : J → ℕ} {dt₁ dt₂ : J → Fin n → ℕ}
    (h : ins l g₁ dt₁ = ins l g₂ dt₂) : g₁ = g₂ ∧ dt₁ = dt₂ := by
  constructor
  · rw [← bPos_ins l g₁ dt₁, h, bPos_ins]
  · rw [← dPos_ins l g₁ dt₁, h, dPos_ins]

theorem prodTup_ins (l : J → Fin (n + 1)) (g : J → ℕ) (dt : J → Fin n → ℕ) :
    prodTup (ins l g dt) = aProd g * prodTup dt := by
  unfold prodTup aProd
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.prod_univ_succAbove _ (l i), ins_apply_same]
  congr 1
  exact Finset.prod_congr rfl fun j _ => ins_apply_succAbove l g dt i j

theorem prodTup_split (t : J → Fin (n + 1) → ℕ) (l : J → Fin (n + 1)) :
    prodTup t = aProd (bPos t l) * prodTup (dPos t l) := by
  conv_lhs => rw [← ins_bPos_dPos t l]
  exact prodTup_ins l _ _

theorem compat_ins (l : J → Fin (n + 1)) (g f : J → ℕ) (dt : J → Fin n → ℕ) :
    compat l (ins l g dt) (ins l f dt) ↔ ∀ i, f i ≠ g i ∧ ∀ j, dt i j ≠ f i := by
  unfold compat
  rw [dPos_ins, dPos_ins]
  simp only [true_and]
  constructor
  · intro h i
    refine ⟨?_, fun j hj => ?_⟩
    · have := h i (l i)
      rwa [ins_apply_same, ins_apply_same] at this
    · have := h i ((l i).succAbove j)
      rw [ins_apply_same, ins_apply_succAbove] at this
      exact this hj.symm
  · intro h i j
    rw [ins_apply_same]
    rcases Fin.eq_self_or_eq_succAbove (l i) j with hj | ⟨j', hj⟩
    · rw [hj, ins_apply_same]; exact (h i).1
    · rw [hj, ins_apply_succAbove]; exact fun e => (h i).2 j' e.symm

end Tuplas

/-- Os dados do operador: uma caixa (`Dados`), o número `nA` de primos auxiliares por intervalo
(o `J` de Lichtman (9.5)) e as escalas `M`, `N` da caixa. -/
structure DadosOp extends Dados where
  nA : ℕ
  M : ℝ
  N : ℝ

namespace DadosOp

variable (O : DadosOp)

/-- `V_i = Σ_{p ∈ 𝒫_i} 1/p`. -/
noncomputable def Vi (i : ℕ) : ℝ := ∑ p ∈ Pint O.α O.x i, (1 : ℝ) / p

/-- `V = ∏_{i ∈ J} V_i`. -/
noncomputable def V : ℝ := ∏ i : O.J, O.Vi i

/-- `w_i(p) = 1/(p·V_i)`. -/
noncomputable def wP (i : ℕ) (p : ℕ) : ℝ := 1 / ((p : ℝ) * O.Vi i)

/-- As famílias de `n` primos distintos ordenados em cada intervalo. -/
noncomputable def Tup (n : ℕ) : Finset (O.J → Fin n → ℕ) :=
  Fintype.piFinset (fun i : O.J => tupInj (Pint O.α O.x i) n)

/-- O tipo dos estados. -/
abbrev Est := (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ)

/-- Posição na caixa `B` de (9.7) e primitividade. -/
def condEst (Dd : ℝ) (v : ℕ × ℕ) : Prop :=
  v.1 ∈ Finset.Icc ⌈Dd * O.Y * O.M⌉₊ ⌊16 * Dd * O.Y * O.M⌋₊ ∧
    v.2 ∈ Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊ ∧ Nat.Coprime v.1 v.2

/-- Os estados de escala `Dd`. -/
noncomputable def estados (Dd : ℝ) : Finset O.Est :=
  ((Finset.Icc ⌈Dd * O.Y * O.M⌉₊ ⌊16 * Dd * O.Y * O.M⌋₊ ×ˢ Finset.Icc ⌈O.N⌉₊ ⌊2 * O.N⌋₊) ×ˢ
    O.Tup (O.nA + 1)).filter (fun s => Nat.Coprime s.1.1 s.1.2 ∧ prodTup s.2 ∣ s.1.1)

/-- O vetor `f(v, t) = ν(x/c)·b(y)` de (9.8). -/
noncomputable def fv (s : O.Est) : ℝ :=
  if s.1.1 / prodTup s.2 ∈ Finset.Ioc O.u₁ O.v₁ ∧ s.1.2 ∈ Finset.Ioc O.u₂ O.v₂ then
    nuZ (zz O.ζ O.x) (s.1.1 / prodTup s.2) * O.b s.1.2 else 0

/-- O peso real de uma transição na posição `l`. -/
noncomputable def pesoT (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) (s s' : O.Est) : ℝ :=
  Dd / prodTup (dPos s.2 l) / O.V * O.η (aProd (bPos s'.2 l) / O.Y) * O.η (aProd (bPos s.2 l) / O.Y)

open Classical in
/-- O termo da transição na posição `l` de (9.10). -/
noncomputable def termoT (Dd : ℝ) (l : O.J → Fin (O.nA + 1)) (s s' : O.Est) : ℂ :=
  if compat l s.2 s'.2 ∧ Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧ (prodTup (dPos s.2 l) : ℝ) < 2 * Dd then
    (O.pesoT Dd l s s' : ℂ) *
      Hmin O.L O.A₀ O.Y (detN s.1 s'.1 / (prodTup (dPos s.2 l) : ℤ)) (aProd (bPos s'.2 l))
        (aProd (bPos s.2 l))
  else 0

/-- O núcleo de `T` (9.10): média sobre as posições. -/
noncomputable def nucleo (Dd : ℝ) (s s' : O.Est) : ℂ :=
  (1 / ((O.nA + 1 : ℝ) ^ O.J.card) : ℝ) * ∑ l : O.J → Fin (O.nA + 1), O.termoT Dd l s s'

/-- O pareamento `Σ_{s, s'} f(s)·T(s, s')·f(s')`. -/
noncomputable def Pair (Dd : ℝ) : ℂ :=
  ∑ s ∈ O.estados Dd, ∑ s' ∈ O.estados Dd, (O.fv s : ℂ) * O.nucleo Dd s s' * (O.fv s' : ℂ)

variable {O}

theorem mem_Tup {n : ℕ} {t : O.J → Fin n → ℕ} :
    t ∈ O.Tup n ↔ ∀ i : O.J, (∀ l, t i l ∈ Pint O.α O.x i) ∧ Function.Injective (t i) := by
  unfold Tup
  rw [Fintype.mem_piFinset]
  exact forall_congr' fun i => mem_tupInj

theorem mem_estados {Dd : ℝ} {s : O.Est} :
    s ∈ O.estados Dd ↔ O.condEst Dd s.1 ∧ s.2 ∈ O.Tup (O.nA + 1) ∧ prodTup s.2 ∣ s.1.1 := by
  unfold estados condEst
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_product]
  tauto

theorem ins_mem_Tup {n : ℕ} (l : O.J → Fin (n + 1)) (g : O.J → ℕ) (dt : O.J → Fin n → ℕ) :
    ins l g dt ∈ O.Tup (n + 1) ↔
      dt ∈ O.Tup n ∧ g ∈ Afam O.α O.x O.J ∧ ∀ i j, dt i j ≠ g i := by
  rw [mem_Tup, mem_Tup, mem_Afam]
  constructor
  · intro h
    refine ⟨fun i => ⟨fun j => ?_, ?_⟩, fun i => ?_, fun i => ?_⟩
    · have := (h i).1 ((l i).succAbove j); rwa [ins_apply_succAbove] at this
    · exact ((insertNth_injective_iff (l i) (g i) (dt i)).mp (h i).2).2
    · have := (h i).1 (l i); rwa [ins_apply_same] at this
    · exact ((insertNth_injective_iff (l i) (g i) (dt i)).mp (h i).2).1
  · rintro ⟨hdt, hg, hne⟩ i
    refine ⟨fun j => ?_, (insertNth_injective_iff (l i) (g i) (dt i)).mpr ⟨hne i, (hdt i).2⟩⟩
    rcases Fin.eq_self_or_eq_succAbove (l i) j with hj | ⟨j', hj⟩
    · rw [hj, ins_apply_same]; exact hg i
    · rw [hj, ins_apply_succAbove]; exact (hdt i).1 j'

theorem dPos_mem_Tup {n : ℕ} {t : O.J → Fin (n + 1) → ℕ} (ht : t ∈ O.Tup (n + 1))
    (l : O.J → Fin (n + 1)) : dPos t l ∈ O.Tup n := by
  rw [← ins_bPos_dPos t l, ins_mem_Tup] at ht
  exact ht.1

theorem bPos_mem_Afam {n : ℕ} {t : O.J → Fin (n + 1) → ℕ} (ht : t ∈ O.Tup (n + 1))
    (l : O.J → Fin (n + 1)) : bPos t l ∈ Afam O.α O.x O.J := by
  rw [← ins_bPos_dPos t l, ins_mem_Tup] at ht
  exact ht.2.1

theorem bPos_fora {n : ℕ} {t : O.J → Fin (n + 1) → ℕ} (ht : t ∈ O.Tup (n + 1))
    (l : O.J → Fin (n + 1)) : ∀ i j, dPos t l i j ≠ bPos t l i := by
  rw [← ins_bPos_dPos t l, ins_mem_Tup] at ht
  exact ht.2.2

theorem prodTup_pos {n : ℕ} {t : O.J → Fin n → ℕ} (ht : t ∈ O.Tup n) : 0 < prodTup t := by
  unfold prodTup
  refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
  exact (prime_of_mem_Pint ((mem_Tup.mp ht i).1 j)).pos

theorem aProd_pos {g : O.J → ℕ} (hg : g ∈ Afam O.α O.x O.J) : 0 < aProd g := by
  unfold aProd
  exact Finset.prod_pos fun i _ => (prime_of_mem_Pint (mem_Afam.mp hg i)).pos

end DadosOp

/-- `det((g·d·m, s), (f·d·r, n)) = d·(g·mn − f·rs)`. -/
theorem detN_conf (g f d m r n s : ℕ) :
    detN (g * d * m, s) (f * d * r, n) =
      (d : ℤ) * ((g : ℤ) * ((m * n : ℕ) : ℤ) - (f : ℤ) * ((r * s : ℕ) : ℤ)) := by
  unfold detN; push_cast; ring

end H1Lichtman

#print axioms H1Lichtman.prodTup_ins
#print axioms H1Lichtman.compat_ins
#print axioms H1Lichtman.DadosOp.ins_mem_Tup
