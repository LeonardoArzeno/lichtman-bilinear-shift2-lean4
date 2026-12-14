/-
# O peso de um passeio: arestas, promoções e nascimentos   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar". Sétima peça do item (d) da etapa 1.3 (média nas bases):
  o peso PsiG de um passeio (H13BijecaoGeral) fatora em Ψ₁ (as arestas e as promoções, com peso de
  nascimento 1) vezes os pesos de nascimento; pendência e promoção ficam escritas só pelo esqueleto
  (tuplas e posições) e pelos vetores, sem a memória.

DEFINIÇÕES
  arrS t g e i, depS t g e i : o primo que chega / sai no intervalo i no passo e.
  pendS t g e p  : p saiu num passo e₀ < e, volta depois de e₀ e não voltou em (e₀, e).
  promoS t g v e p v' : em toda saída guardada de p antes de e, linP p v_{e₀} = linP p v'.
  NasG bw v₀ f g = ∏ bw(entradas iniciais, v₀) · ∏_{e,i} (se pendS: 1, senão bw(primo que chega, v_{e+1})).
  KwTZ Dd t t' l n : o núcleo de uma aresta com o determinante n no lugar de detN.
  promoF t g v e i : 1 se o primo que chega não está guardado; senão [promoS].

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `arr_passeioL`, `dep_passeioL`, `pend_passeioL`, `promo_passeioL` : a pendência e a reta guardada
    de `passeioL` em termos do esqueleto.
  * `fatorChega_fat` : fatorChega bw = fatorChega 1 · (se guardado: 1, senão bw).
  * `PsiG_fator` : PsiG bw = PsiG 1 · NasG bw.
  * `KwL_eq` : KwL = [bomL s ∧ bomL s'] · KwTZ(…, detN s s').
  * `PsiG1_eq` : PsiG 1 = [compat]·[pontas = v₀]·∏_e (KwL_e · ∏_i promoF).

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * Lichtman §11 (guardar ⟺ o primo volta; o peso de nascimento é o único lugar onde entra a base).
-/
import H13MediaPasseio
import H13BijecaoGeral
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. O esqueleto de um passeio: tuplas e posições -/

section Esq

variable {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) (g : Fin N → (O.J → Fin (O.nA + 1)))

/-- O primo que chega no intervalo `i` no passo `e`. -/
def arrS (e : Fin N) (i : O.J) : ℕ := t e.succ i (g e i)

/-- O primo que sai do intervalo `i` no passo `e`. -/
def depS (e : Fin N) (i : O.J) : ℕ := t e.castSucc i (g e i)

/-- `p` está guardado antes do passo `e` (saiu num passo `e₀ < e`, volta depois e não voltou em
`(e₀, e)`). -/
def pendS (e : Fin N) (p : ℕ) : Prop :=
  ∃ e₀ : Fin N, e₀ < e ∧ ∃ i : O.J, (∃ e' : Fin N, e₀ < e' ∧ arrS t g e' i = depS t g e₀ i) ∧
    depS t g e₀ i = p ∧ ∀ e₁ : Fin N, e₀ < e₁ → e₁ < e → ∀ i' : O.J, p ≠ arrS t g e₁ i'

/-- A condição da reta de um primo promovido, com os vetores `v`. -/
def promoS (v : Fin (N + 1) → ℕ × ℕ) (e : Fin N) (p : ℕ) (v' : ℕ × ℕ) : Prop :=
  ∀ e₀ : Fin N, e₀ < e → ∀ i : O.J, (∃ e' : Fin N, e₀ < e' ∧ arrS t g e' i = depS t g e₀ i) →
    depS t g e₀ i = p → (∀ e₁ : Fin N, e₀ < e₁ → e₁ < e → ∀ i' : O.J, p ≠ arrS t g e₁ i') →
    linP p (v e₀.castSucc) = linP p v'

end Esq

/-! ## 2. O esqueleto do passeio `passeioL` -/

section PL

variable {Dd : ℝ} {N : ℕ} (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1)))
  (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2)

theorem arr_passeioL (k : ℕ) (hk : k < N) (i : O.J) :
    (passeioL f g hc).arr k i = arrS (fun j => (f j).1.2) g ⟨k, hk⟩ i := by
  unfold Passeio.arr arrS
  rw [passeioL_T f g hc (k + 1) (by omega), passeioL_L f g hc k hk]
  rfl

theorem dep_passeioL (k : ℕ) (hk : k < N) (i : O.J) :
    (passeioL f g hc).dep k i = depS (fun j => (f j).1.2) g ⟨k, hk⟩ i := by
  unfold Passeio.dep depS
  rw [passeioL_T f g hc k (by omega), passeioL_L f g hc k hk]
  rfl

theorem N_passeioL : (passeioL f g hc).N = N := rfl

theorem pend_passeioL (e : Fin N) (p : ℕ) :
    (passeioL f g hc).pend (passeioL f g hc).Scan e.1 p ↔ pendS (fun j => (f j).1.2) g e p := by
  rw [Passeio.pend_iff]
  constructor
  · rintro ⟨k₀, hk₀, i, hi, hd, hna⟩
    rw [Passeio.mem_Scan] at hi
    obtain ⟨k', h1, h2, h3⟩ := hi
    have hk₀N : k₀ < N := by omega
    refine ⟨⟨k₀, hk₀N⟩, hk₀, i, ⟨⟨k', h2⟩, h1, ?_⟩, ?_, ?_⟩
    · rw [← arr_passeioL f g hc k' h2, ← dep_passeioL f g hc k₀ hk₀N]; exact h3
    · rw [← dep_passeioL f g hc k₀ hk₀N]; exact hd
    · intro e₁ he₁ he₁' i'
      rw [← arr_passeioL f g hc e₁.1 e₁.2]
      exact hna e₁.1 he₁ he₁' i'
  · rintro ⟨e₀, he₀, i, ⟨e', h1, h2⟩, hd, hna⟩
    refine ⟨e₀.1, he₀, i, ?_, ?_, ?_⟩
    · rw [Passeio.mem_Scan]
      refine ⟨e'.1, h1, e'.2, ?_⟩
      rw [arr_passeioL f g hc e'.1 e'.2, dep_passeioL f g hc e₀.1 e₀.2]; exact h2
    · rw [dep_passeioL f g hc e₀.1 e₀.2]; exact hd
    · intro k₁ hk₁ hk₁' i'
      have hk₁N : k₁ < N := by omega
      rw [arr_passeioL f g hc k₁ hk₁N]
      exact hna ⟨k₁, hk₁N⟩ hk₁ hk₁' i'

theorem promo_passeioL (e : Fin N) (p : ℕ) (v' : ℕ × ℕ) :
    (∀ ℓ, (p, ℓ) ∈ (passeioL f g hc).memG (passeioL f g hc).Scan e.1 → ℓ = linP p v') ↔
      promoS (fun j => (f j).1.2) g (fun j => (f j).1.1) e p v' := by
  constructor
  · intro h e₀ he₀ i hi hd hna
    have hmem : (p, linP p ((f e₀.castSucc).1.1)) ∈
        (passeioL f g hc).memG (passeioL f g hc).Scan e.1 := by
      rw [Passeio.mem_memG]
      refine ⟨e₀.1, he₀, i, ?_, ?_, ?_⟩
      · rw [Passeio.mem_Scan]
        obtain ⟨e', h1, h2⟩ := hi
        refine ⟨e'.1, h1, e'.2, ?_⟩
        rw [arr_passeioL f g hc e'.1 e'.2, dep_passeioL f g hc e₀.1 e₀.2]; exact h2
      · rw [dep_passeioL f g hc e₀.1 e₀.2, passeioL_V f g hc e₀.1 (by omega)]
        simp only [Prod.mk.injEq]
        refine ⟨hd.symm, ?_⟩
        rw [hd]; rfl
      · intro k₁ hk₁ hk₁' i'
        have hk₁N : k₁ < N := by omega
        rw [arr_passeioL f g hc k₁ hk₁N]
        exact hna ⟨k₁, hk₁N⟩ hk₁ hk₁' i'
    exact h _ hmem
  · intro h ℓ hℓ
    rw [Passeio.mem_memG] at hℓ
    obtain ⟨k₀, hk₀, i, hi, hq, hna⟩ := hℓ
    have hk₀N : k₀ < N := by omega
    rw [Passeio.mem_Scan] at hi
    obtain ⟨k', h1, h2, h3⟩ := hi
    have hd : depS (fun j => (f j).1.2) g ⟨k₀, hk₀N⟩ i = p := by
      rw [← dep_passeioL f g hc k₀ hk₀N]
      exact (congrArg Prod.fst hq).symm
    have hl : ℓ = linP p ((f (⟨k₀, hk₀N⟩ : Fin N).castSucc).1.1) := by
      have := congrArg Prod.snd hq
      simp only at this
      rw [this, passeioL_V f g hc k₀ (by omega), dep_passeioL f g hc k₀ hk₀N, hd]
      rfl
    rw [hl]
    refine h ⟨k₀, hk₀N⟩ hk₀ i ⟨⟨k', h2⟩, h1, ?_⟩ hd ?_
    · rw [← arr_passeioL f g hc k' h2, ← dep_passeioL f g hc k₀ hk₀N]; exact h3
    · intro e₁ he₁ he₁' i'
      rw [← arr_passeioL f g hc e₁.1 e₁.2]
      have := hna e₁.1 he₁ he₁' i'
      simpa using this

end PL

/-! ## 3. A fatoração do peso de um passeio -/

theorem fatorChega_fat (bw : ℕ → ℕ × ℕ → ℝ) (P : Finset (ℕ × ℕ)) (a : ℕ) (v' : ℕ × ℕ) :
    fatorChega bw P a v' = fatorChega (fun _ _ => 1) P a v' *
      (by classical exact if ∃ ℓ, (a, ℓ) ∈ P then 1 else bw a v') := by
  classical
  unfold fatorChega
  split_ifs <;> simp

open Classical in
/-- Os pesos de nascimento de um passeio: as entradas iniciais e os primos que chegam sem estar
guardados. -/
noncomputable def NasG (bw : ℕ → ℕ × ℕ → ℝ) {Dd : ℝ} {N : ℕ} (v₀ : ℕ × ℕ)
    (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1))) : ℝ :=
  (∏ i : O.J, ∏ j : Fin (O.nA + 1), bw ((f 0).1.2 i j) v₀) *
    ∏ e : Fin N, ∏ i : O.J, (if pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i)
      then 1 else bw (arrS (fun j => (f j).1.2) g e i) (f e.succ).1.1)

open Classical in
/-- **O peso de um passeio fatora**: `Ψ_bw = Ψ_1·(pesos de nascimento)`. -/
theorem PsiG_fator (bw : ℕ → ℕ × ℕ → ℝ) {Dd : ℝ} {N : ℕ} (v₀ : ℕ × ℕ)
    (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1))) :
    O.PsiG bw Dd N v₀ f g = O.PsiG (fun _ _ => 1) Dd N v₀ f g * ((O.NasG bw v₀ f g : ℝ) : ℂ) := by
  unfold PsiG
  by_cases hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2
  · rw [dif_pos hc, dif_pos hc]
    have hf : ∀ e : Fin N, (∏ i : O.J, fatorChega bw ((passeioL f g hc).memG (passeioL f g hc).Scan e.1)
        ((f e.succ).1.2 i (g e i)) (f e.succ).1.1) =
        (∏ i : O.J, fatorChega (fun _ _ => 1) ((passeioL f g hc).memG (passeioL f g hc).Scan e.1)
          ((f e.succ).1.2 i (g e i)) (f e.succ).1.1) *
        ∏ i : O.J, (if pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i)
          then 1 else bw (arrS (fun j => (f j).1.2) g e i) (f e.succ).1.1) := by
      intro e
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [fatorChega_fat bw]
      congr 1
      have hp := pend_passeioL f g hc e ((f e.succ).1.2 i (g e i))
      unfold Passeio.pend at hp
      have harr : (f e.succ).1.2 i (g e i) = arrS (fun j => (f j).1.2) g e i := rfl
      rw [harr] at hp ⊢
      by_cases h : pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i)
      · rw [if_pos h, if_pos (hp.mpr h)]
      · rw [if_neg h, if_neg (fun h' => h (hp.mp h'))]
    simp_rw [hf]
    unfold NasG
    simp only [Finset.prod_const_one]
    push_cast
    rw [Finset.prod_mul_distrib]
    simp_rw [Finset.prod_mul_distrib]
    ring
  · rw [dif_neg hc, dif_neg hc, zero_mul]

/-! ## 4. O núcleo de uma aresta sem os testes e o peso Ψ₁ sem a memória -/

section defsK
variable (O)

open Classical in
/-- O núcleo de uma aresta em função das tuplas, da posição e do determinante `n`. -/
noncomputable def KwTZ (Dd : ℝ) (t t' : O.J → Fin (O.nA + 1) → ℕ) (l : O.J → Fin (O.nA + 1))
    (n : ℤ) : ℂ :=
  if compat l t t' ∧ Dd ≤ (prodTup (dPos t l) : ℝ) ∧ (prodTup (dPos t l) : ℝ) < 2 * Dd ∧
      (prodTup (dPos t l) : ℤ) ∣ n then
    ((1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.pesoT Dd l ((0, 0), t) ((0, 0), t') : ℝ) : ℂ) *
      Hmin O.L O.A₀ O.Y (n / (prodTup (dPos t l) : ℤ)) (aProd (bPos t' l)) (aProd (bPos t l))
  else 0

open Classical in
/-- O fator de promoção de um primo que chega (com os vetores `v`). -/
noncomputable def promoF {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ))
    (g : Fin N → (O.J → Fin (O.nA + 1))) (v : Fin (N + 1) → ℕ × ℕ) (e : Fin N) (i : O.J) : ℝ :=
  if pendS t g e (arrS t g e i) then
    (if promoS t g v e (arrS t g e i) (v e.succ) then 1 else 0) else 1

end defsK

open Classical in
theorem KwL_eq (Dd : ℝ) (s : O.Est) (l : O.J → Fin (O.nA + 1)) (s' : O.Est) :
    O.KwL Dd s l s' = (if O.bomL s ∧ O.bomL s' then (1 : ℂ) else 0) *
      O.KwTZ Dd s.2 s'.2 l (detN s.1 s'.1) := by
  have hp : O.pesoT Dd l s s' = O.pesoT Dd l ((0, 0), s.2) ((0, 0), s'.2) := by unfold pesoT; rfl
  unfold KwL KwTZ
  rw [hp]
  by_cases hb : O.bomL s ∧ O.bomL s'
  · rw [if_pos hb, one_mul]
    by_cases hc : compat l s.2 s'.2 ∧ Dd ≤ (prodTup (dPos s.2 l) : ℝ) ∧
        (prodTup (dPos s.2 l) : ℝ) < 2 * Dd ∧ (prodTup (dPos s.2 l) : ℤ) ∣ detN s.1 s'.1
    · rw [if_pos ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hb.1, hb.2⟩, if_pos hc]
    · rw [if_neg (fun h => hc ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩), if_neg hc]
  · rw [if_neg hb, zero_mul, if_neg (fun h => hb ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩)]

open Classical in
/-- **O peso Ψ₁ sem a memória**: as arestas e as promoções escritas pelo esqueleto. -/
theorem PsiG1_eq {Dd : ℝ} {N : ℕ} (v₀ : ℕ × ℕ) (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1))) :
    O.PsiG (fun _ _ => 1) Dd N v₀ f g =
      if ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2 then
        (if (f 0).1.1 = v₀ then (1 : ℂ) else 0) * (if (f (Fin.last N)).1.1 = v₀ then (1 : ℂ) else 0) *
          ∏ e : Fin N, (O.KwL Dd (f e.castSucc).1 (g e) (f e.succ).1 *
            ((∏ i : O.J, O.promoF (fun j => (f j).1.2) g (fun j => (f j).1.1) e i : ℝ) : ℂ))
      else 0 := by
  unfold PsiG
  by_cases hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2
  · rw [dif_pos hc, if_pos hc]
    simp only [Finset.prod_const_one, Complex.ofReal_one, mul_one]
    congr 1
    refine Finset.prod_congr rfl (fun e _ => ?_)
    congr 2
    refine Finset.prod_congr rfl (fun i _ => ?_)
    have harr : (f e.succ).1.2 i (g e i) = arrS (fun j => (f j).1.2) g e i := rfl
    rw [harr]
    unfold fatorChega promoF
    have hp := pend_passeioL f g hc e (arrS (fun j => (f j).1.2) g e i)
    unfold Passeio.pend at hp
    have hq := promo_passeioL f g hc e (arrS (fun j => (f j).1.2) g e i) (f e.succ).1.1
    by_cases h : pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i)
    · rw [if_pos (hp.mpr h), if_pos h]
      by_cases h' : promoS (fun j => (f j).1.2) g (fun j => (f j).1.1) e
          (arrS (fun j => (f j).1.2) g e i) (f e.succ).1.1
      · rw [if_pos (hq.mpr h'), if_pos h']
      · rw [if_neg (fun h'' => h' (hq.mp h'')), if_neg h']
    · rw [if_neg (fun h'' => h (hp.mp h'')), if_neg h]
  · rw [dif_neg hc, if_neg hc]

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.pend_passeioL
#print axioms H1Lichtman.DadosOp.promo_passeioL
#print axioms H1Lichtman.DadosOp.PsiG_fator
#print axioms H1Lichtman.DadosOp.KwL_eq
#print axioms H1Lichtman.DadosOp.PsiG1_eq
