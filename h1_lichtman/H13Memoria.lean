/-
# O processo com memória do §11 de Lichtman (vidas dos primos)   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". As definições do operador E_j de
  Lichtman §11 (com a memória de primos pendentes de Lichtman / OpenAI §4.2), em coordenadas absolutas.
  Para uma base v₀ fixa, o momento médio é ⟨β₀, E^{2R} b_f⟩ com nascimentos distintos; com o peso de
  nascimento "verdadeiro" ([p | x]) no lugar de 1/(p+1) a mesma expressão dá o momento verdadeiro.

DEFINIÇÕES
  linP p v       = a reta de v mod p, codificada em {0, …, p}: p se p | x; senão (y·x⁻¹ mod p).
  nuP p          = 1/(V_i·(p+1)) para p ∈ 𝒫_i  (ν_i(p) de Lichtman (11.3)).
  EstM           = (v, t, P): vetor, tuplas ativas (sem a condição ∏t | x), memória P de pares
                   (primo pendente, reta).
  medM σ         = ∏_{ativos} ν · ∏_{(p, ℓ) ∈ P} ν(p)   (medida de contagem nas retas).
  Escolha c = (l, S): posições que saem (uma por intervalo) e o conjunto S dos intervalos cujo primo que
  sai é guardado (os outros morrem).
  memNova P l S v t t' = (P sem os pares dos primos que chegam) ∪ {(b_i, linP b_i v) : i ∈ S}.
  fatorChega bw P a v' = [a pendente]·[todas as retas guardadas de a = linP a v'] + [a não pendente]·bw a v'
                   (promoção ou nascimento; bw = peso de nascimento).
  transM bw D σ c σ' = (nA+1)^{−k}·[compat, D ≤ d < 2D, d | det(v, v'), P' = memNova, σ e σ' bons]
                   ·pesoT·H^min(det/d; a, b)·∏_i fatorChega(a_i)   (d = produto compartilhado).
  bwMedio p v = 1/(p+1);  bwVerd p v = [p | x(v)].
  ini bw v₀ σ    = [v = v₀, P = ∅]·∏_{i,j} bw(t_ij, v₀)/V_i;   fim v₀ σ = [v = v₀, P = ∅].

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `linP_iff` : p primo, v e v' não nulos mod p ⟹ (linP p v = linP p v' ⟺ p | det(v, v')).
  * `linP_le` : linP p v ≤ p  (p ≥ 1).
  * `nuP_nonneg`, `nuP_eq` : ν(p) ≥ 0 e ν(p) = 1/(V_i(p+1)) para p ∈ 𝒫_i (intervalos disjuntos).
  * `fatorChega_abs_le` : |fatorChega| ≤ max 1 |bw|.

HIPÓTESES (não provadas aqui)
  * nenhuma.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses.
-/
import H13Prop91A1
import H13Colisao
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

/-! ## 1. Retas mod p -/

/-- A reta de `v` mod `p`, codificada em `{0, …, p}`. -/
noncomputable def linP (p : ℕ) (v : ℕ × ℕ) : ℕ :=
  if (p : ℤ) ∣ (v.1 : ℤ) then p else ((v.2 : ZMod p) * ((v.1 : ZMod p))⁻¹).val

theorem linP_le {p : ℕ} (hp : 0 < p) (v : ℕ × ℕ) : linP p v ≤ p := by
  unfold linP
  split_ifs with h
  · exact le_rfl
  · have : NeZero p := ⟨hp.ne'⟩
    exact (ZMod.val_lt _).le

/-- **Retas e determinantes**: para `p` primo e `v, v'` não nulos mod `p`,
`linP p v = linP p v' ⟺ p | det(v, v')`. -/
theorem linP_iff {p : ℕ} (hp : p.Prime) {v v' : ℕ × ℕ}
    (hv : ¬ ((p : ℤ) ∣ (v.1 : ℤ) ∧ (p : ℤ) ∣ (v.2 : ℤ)))
    (hv' : ¬ ((p : ℤ) ∣ (v'.1 : ℤ) ∧ (p : ℤ) ∣ (v'.2 : ℤ))) :
    linP p v = linP p v' ↔ (p : ℤ) ∣ detN v v' := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : ∀ n : ℕ, (p : ℤ) ∣ (n : ℤ) ↔ ((n : ZMod p) = 0) := fun n => by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
  have hdet : (p : ℤ) ∣ detN v v' ↔
      ((v.1 : ZMod p) * (v'.2 : ZMod p) - (v.2 : ZMod p) * (v'.1 : ZMod p) = 0) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; unfold detN; push_cast; rfl
  rw [hdet]
  unfold linP
  by_cases h1 : (p : ℤ) ∣ (v.1 : ℤ)
  · have h1' : (v.1 : ZMod p) = 0 := (hz _).mp h1
    have h2' : (v.2 : ZMod p) ≠ 0 := fun h => hv ⟨h1, (hz _).mpr h⟩
    rw [if_pos h1]
    by_cases h3 : (p : ℤ) ∣ (v'.1 : ℤ)
    · have h3' : (v'.1 : ZMod p) = 0 := (hz _).mp h3
      rw [if_pos h3, h1', h3']; simp
    · have h3' : (v'.1 : ZMod p) ≠ 0 := fun h => h3 ((hz _).mpr h)
      rw [if_neg h3, h1']
      have hlt := ZMod.val_lt ((v'.2 : ZMod p) * (v'.1 : ZMod p)⁻¹)
      constructor
      · intro h; omega
      · intro h
        exfalso
        have : (v.2 : ZMod p) * (v'.1 : ZMod p) = 0 := by linear_combination -h
        exact mul_ne_zero h2' h3' this
  · have h1' : (v.1 : ZMod p) ≠ 0 := fun h => h1 ((hz _).mpr h)
    rw [if_neg h1]
    by_cases h3 : (p : ℤ) ∣ (v'.1 : ℤ)
    · have h3' : (v'.1 : ZMod p) = 0 := (hz _).mp h3
      have h4' : (v'.2 : ZMod p) ≠ 0 := fun h => hv' ⟨h3, (hz _).mpr h⟩
      rw [if_pos h3, h3']
      have hlt := ZMod.val_lt ((v.2 : ZMod p) * (v.1 : ZMod p)⁻¹)
      constructor
      · intro h; omega
      · intro h
        exfalso
        have : (v.1 : ZMod p) * (v'.2 : ZMod p) = 0 := by linear_combination h
        exact mul_ne_zero h1' h4' this
    · have h3' : (v'.1 : ZMod p) ≠ 0 := fun h => h3 ((hz _).mpr h)
      rw [if_neg h3, (ZMod.val_injective p).eq_iff]
      constructor
      · intro h
        have e : (v.2 : ZMod p) * (v'.1 : ZMod p) = (v'.2 : ZMod p) * (v.1 : ZMod p) := by
          field_simp at h
          linear_combination h
        linear_combination -e
      · intro h
        field_simp
        linear_combination -h

/-! ## 2. Os pesos dos primos -/

namespace DadosOp

variable (O : DadosOp)

/-- `ν(p) = 1/(V_i·(p+1))` para `p ∈ 𝒫_i`. -/
noncomputable def nuP (p : ℕ) : ℝ :=
  ∑ i ∈ O.J, if p ∈ Pint O.α O.x i then 1 / (O.Vi i * ((p : ℝ) + 1)) else 0

/-- O estado com memória. -/
abbrev EstM := (ℕ × ℕ) × (O.J → Fin (O.nA + 1) → ℕ) × Finset (ℕ × ℕ)

/-- A medida do estado. -/
noncomputable def medM (σ : O.EstM) : ℝ :=
  (∏ i : O.J, ∏ j : Fin (O.nA + 1), O.nuP (σ.2.1 i j)) * ∏ q ∈ σ.2.2, O.nuP q.1

/-- A escolha de uma aresta: posições que saem e intervalos guardados. -/
abbrev Escolha := (O.J → Fin (O.nA + 1)) × Finset O.J

/-- A memória depois da aresta. -/
noncomputable def memNova (P : Finset (ℕ × ℕ)) (c : O.Escolha) (v : ℕ × ℕ)
    (t t' : O.J → Fin (O.nA + 1) → ℕ) : Finset (ℕ × ℕ) :=
  (P.filter (fun q => ∀ i : O.J, q.1 ≠ t' i (c.1 i))) ∪
    c.2.image (fun i => (t i (c.1 i), linP (t i (c.1 i)) v))

open Classical in
/-- O fator de um primo que chega: promoção (com a reta guardada) ou nascimento (peso `bw`). -/
noncomputable def fatorChega (bw : ℕ → ℕ × ℕ → ℝ) (P : Finset (ℕ × ℕ)) (a : ℕ) (v' : ℕ × ℕ) : ℝ :=
  if ∃ ℓ, (a, ℓ) ∈ P then (if ∀ ℓ, (a, ℓ) ∈ P → ℓ = linP a v' then 1 else 0) else bw a v'

/-- O peso médio de nascimento `1/(p+1)`. -/
noncomputable def bwMedio (p : ℕ) (_v : ℕ × ℕ) : ℝ := 1 / ((p : ℝ) + 1)

open Classical in
/-- O peso verdadeiro de nascimento `[p | x(v)]`. -/
noncomputable def bwVerd (p : ℕ) (v : ℕ × ℕ) : ℝ := if p ∣ v.1 then 1 else 0

open Classical in
/-- **A transição elementar** de Lichtman §11 (com o peso de nascimento `bw`). -/
noncomputable def transM (bw : ℕ → ℕ × ℕ → ℝ) (Dd : ℝ) (σ : O.EstM) (c : O.Escolha)
    (σ' : O.EstM) : ℂ :=
  if compat c.1 σ.2.1 σ'.2.1 ∧ Dd ≤ (prodTup (dPos σ.2.1 c.1) : ℝ) ∧
      (prodTup (dPos σ.2.1 c.1) : ℝ) < 2 * Dd ∧
      (prodTup (dPos σ.2.1 c.1) : ℤ) ∣ detN σ.1 σ'.1 ∧
      σ'.2.2 = O.memNova σ.2.2 c σ.1 σ.2.1 σ'.2.1 ∧
      O.bomL (σ.1, σ.2.1) ∧ O.bomL (σ'.1, σ'.2.1) then
    ((1 / ((O.nA + 1 : ℝ) ^ O.J.card) * O.pesoT Dd c.1 (σ.1, σ.2.1) (σ'.1, σ'.2.1) *
      ∏ i : O.J, fatorChega bw σ.2.2 (σ'.2.1 i (c.1 i)) σ'.1 : ℝ) : ℂ) *
      Hmin O.L O.A₀ O.Y (detN σ.1 σ'.1 / (prodTup (dPos σ.2.1 c.1) : ℤ))
        (aProd (bPos σ'.2.1 c.1)) (aProd (bPos σ.2.1 c.1))
  else 0

open Classical in
/-- O vetor inicial: base `v₀`, memória vazia, tuplas com o peso de nascimento. -/
noncomputable def ini (bw : ℕ → ℕ × ℕ → ℝ) (v₀ : ℕ × ℕ) (σ : O.EstM) : ℝ :=
  if σ.1 = v₀ ∧ σ.2.2 = ∅ then ∏ i : O.J, ∏ j : Fin (O.nA + 1), bw (σ.2.1 i j) v₀ / O.Vi i
  else 0

open Classical in
/-- O vetor final: base `v₀` e memória vazia. -/
noncomputable def fim (v₀ : ℕ × ℕ) (σ : O.EstM) : ℝ := if σ.1 = v₀ ∧ σ.2.2 = ∅ then 1 else 0

variable {O}

theorem nuP_nonneg (hV : ∀ i ∈ O.J, 0 < O.Vi i) (p : ℕ) : 0 ≤ O.nuP p := by
  unfold nuP
  refine Finset.sum_nonneg (fun i hi => ?_)
  split_ifs
  · have := hV i hi; positivity
  · exact le_rfl

/-- Intervalos disjuntos: `ν(p) = 1/(V_i(p+1))` para `p ∈ 𝒫_i`. -/
theorem nuP_eq (hdisj : ∀ i ∈ O.J, ∀ i' ∈ O.J, i ≠ i' → Disjoint (Pint O.α O.x i) (Pint O.α O.x i'))
    {i : ℕ} (hi : i ∈ O.J) {p : ℕ} (hp : p ∈ Pint O.α O.x i) :
    O.nuP p = 1 / (O.Vi i * ((p : ℝ) + 1)) := by
  unfold nuP
  rw [Finset.sum_eq_single i]
  · rw [if_pos hp]
  · intro i' hi' hne
    rw [if_neg]
    intro hp'
    exact Finset.disjoint_left.mp (hdisj i hi i' hi' hne.symm) hp hp'
  · intro h; exact absurd hi h

theorem fatorChega_abs_le (bw : ℕ → ℕ × ℕ → ℝ) (P : Finset (ℕ × ℕ)) (a : ℕ) (v' : ℕ × ℕ) :
    |fatorChega bw P a v'| ≤ max 1 |bw a v'| := by
  unfold fatorChega
  split_ifs
  · simp
  · simp
  · exact le_max_right _ _

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.linP_iff
#print axioms H1Lichtman.DadosOp.nuP_eq
