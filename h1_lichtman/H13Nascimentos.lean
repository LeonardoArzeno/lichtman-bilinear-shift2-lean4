/-
# Os nascimentos de um passeio como primos distintos com direções   (14/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 14/12/2026: "continue ate terminar" / "continua". Oitava peça do item (d) da etapa 1.3
  (média nas bases): os pesos de nascimento NasG de um passeio são um produto sobre os nascimentos
  (entradas iniciais e chegadas de primos não guardados); esses primos são distintos, e por isso o
  peso verdadeiro é a divisibilidade da Cor. 10.1 e o peso médio é ∏ 1/(p+1).

DEFINIÇÕES
  IdxB O N  = (J × Fin(nA+1)) ⊕ (Fin N × J)  (índices de nascimento).
  bornS t g : todas as entradas iniciais e as chegadas (e, i) com o primo não guardado.
  prB t g b : o primo do nascimento b;  dirB w b : (1, 0) para as iniciais, w_{e+1} para as chegadas.
  psH t g   = os primos nascidos;  uH t g w p = a direção do nascimento de p.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `NasG_born` : NasG bw = ∏_{b ∈ bornS} bw(prB b, vetor do nascimento).
  * `born_inj` : (HipSup, passeio compatível) prB é injetiva em bornS.
  * `NasG_verd` : com relV v₀ v_j = w_j, NasG bwVerd = [∀ b, prB b | x₀·dir₁ + x̄₀·dir₂].
  * `NasG_medio` : NasG bwMedio = ∏_{b} 1/(prB b + 1).
  * `divP_psH`, `prod_psH` : (injetiva) a mesma coisa em termos de psH, uH.
  * `psH_primo`, `uH_prim` : os primos nascidos são primos e não dividem as duas coordenadas da
    direção (w primitivo).

HIPÓTESES (não provadas aqui)
  * `HipSup` (intervalos disjuntos; vem dos dados).

DE ONDE VÊM AS HIPÓTESES
  * Lichtman §11 (nascimentos distintos) e Cor. 10.1.
-/
import H13FatorPasseio
import Mathlib.Tactic

open Finset

namespace H1Lichtman

open CotaDoVazamento

namespace DadosOp

variable {O : DadosOp}

/-! ## 1. Os nascimentos de um esqueleto -/

/-- O índice dos nascimentos: entradas iniciais `(i, j)` e chegadas `(e, i)`. -/
abbrev IdxB (O : DadosOp) (N : ℕ) := (O.J × Fin (O.nA + 1)) ⊕ (Fin N × O.J)

section Nasc

variable {N : ℕ} (t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)) (g : Fin N → (O.J → Fin (O.nA + 1)))

open Classical in
/-- Os nascimentos: todas as entradas iniciais e as chegadas de primos não guardados. -/
noncomputable def bornS : Finset (O.IdxB N) :=
  (Finset.univ : Finset (O.J × Fin (O.nA + 1))).disjSum
    (Finset.univ.filter (fun ei : Fin N × O.J => ¬ pendS t g ei.1 (arrS t g ei.1 ei.2)))

/-- O primo de um nascimento. -/
def prB : O.IdxB N → ℕ := Sum.elim (fun ij => t 0 ij.1 ij.2) (fun ei => arrS t g ei.1 ei.2)

/-- A direção relativa de um nascimento: `(1, 0)` para as entradas iniciais, `w_{e+1}` para as chegadas. -/
def dirB (w : Fin (N + 1) → ℤ × ℤ) : O.IdxB N → ℤ × ℤ :=
  Sum.elim (fun _ => ((1 : ℤ), (0 : ℤ))) (fun ei => w ei.1.succ)

/-- Os primos nascidos. -/
noncomputable def psH : Finset ℕ := (bornS t g).image (prB t g)

open Classical in
/-- A direção de cada primo nascido (escolhida entre os seus nascimentos). -/
noncomputable def uH (w : Fin (N + 1) → ℤ × ℤ) : ℕ → ℤ × ℤ := fun p =>
  if h : ∃ b ∈ bornS t g, prB t g b = p then dirB w (Classical.choose h) else (1, 0)

end Nasc

/-! ## 2. Os pesos de nascimento como produto sobre os nascimentos -/

open Classical in
theorem NasG_born (bw : ℕ → ℕ × ℕ → ℝ) {Dd : ℝ} {N : ℕ} (v₀ : ℕ × ℕ)
    (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1))) :
    O.NasG bw v₀ f g = ∏ b ∈ bornS (fun j => (f j).1.2) g,
      bw (prB (fun j => (f j).1.2) g b) (Sum.elim (fun _ => v₀) (fun ei => (f ei.1.succ).1.1) b) := by
  unfold NasG bornS
  rw [Finset.prod_disjSum]
  congr 1
  · rw [← Finset.univ_product_univ, Finset.prod_product]
    rfl
  · rw [Finset.prod_filter, ← Finset.univ_product_univ, Finset.prod_product]
    refine Finset.prod_congr rfl (fun e _ => Finset.prod_congr rfl (fun i _ => ?_))
    simp only [prB, Sum.elim_inr]
    by_cases h : pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i)
    · rw [if_pos h, if_neg (not_not.mpr h)]
    · rw [if_neg h, if_pos h]

/-- **Os primos nascidos são distintos.** -/
theorem born_inj (HS : O.HipSup) {Dd : ℝ} {N : ℕ} (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1)))
    (hc : ∀ e : Fin N, compat (g e) (f e.castSucc).1.2 (f e.succ).1.2) :
    Set.InjOn (prB (fun j => (f j).1.2) g) (bornS (fun j => (f j).1.2) g) := by
  classical
  set W := passeioL f g hc
  have hT0 : (f 0).1.2 ∈ O.Tup (O.nA + 1) := (mem_estadosL.mp (f 0).2).2
  have hpend : ∀ e : Fin N, ∀ i : O.J,
      ¬ pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i) →
      ¬ W.pend W.Scan e.1 (W.arr e.1 i) := by
    intro e i h h'
    rw [arr_passeioL f g hc e.1 e.2 i] at h'
    exact h ((pend_passeioL f g hc e _).mp h')
  have harr : ∀ e : Fin N, ∀ i : O.J, arrS (fun j => (f j).1.2) g e i = W.arr e.1 i := by
    intro e i; rw [arr_passeioL f g hc e.1 e.2 i]
  have hT : ∀ i j, (f 0).1.2 i j = W.T 0 i j := by
    intro i j; rw [passeioL_T f g hc 0 (Nat.zero_le _)]; rfl
  intro b hb b' hb' heq
  rcases b with ⟨i, j⟩ | ⟨e, i⟩ <;> rcases b' with ⟨i', j'⟩ | ⟨e', i'⟩
  · -- duas entradas iniciais
    simp only [prB, Sum.elim_inl] at heq
    have h1 := ((mem_Tup.mp hT0) i).1 j
    have h2 := ((mem_Tup.mp hT0) i').1 j'
    rw [heq] at h1
    have hii : i = i' := int_unico HS h1 h2
    subst hii
    have hjj : j = j' := ((mem_Tup.mp hT0) i).2 heq
    rw [hjj]
  · -- entrada inicial e chegada
    simp only [prB, Sum.elim_inl, Sum.elim_inr] at heq
    have hb'' : ¬ pendS (fun j => (f j).1.2) g e' (arrS (fun j => (f j).1.2) g e' i') := by
      simpa [bornS] using hb'
    have := W.nasc_nao_inicial HS (k := e'.1) e'.2 i' (hpend e' i' hb'') i j
    rw [← harr, ← hT] at this
    exact absurd heq.symm this
  · -- chegada e entrada inicial
    simp only [prB, Sum.elim_inl, Sum.elim_inr] at heq
    have hb'' : ¬ pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i) := by
      simpa [bornS] using hb
    have := W.nasc_nao_inicial HS (k := e.1) e.2 i (hpend e i hb'') i' j'
    rw [← harr, ← hT] at this
    exact absurd heq this
  · -- duas chegadas
    simp only [prB, Sum.elim_inr] at heq
    have hb1 : ¬ pendS (fun j => (f j).1.2) g e (arrS (fun j => (f j).1.2) g e i) := by
      simpa [bornS] using hb
    have hb2 : ¬ pendS (fun j => (f j).1.2) g e' (arrS (fun j => (f j).1.2) g e' i') := by
      simpa [bornS] using hb'
    rcases lt_trichotomy e.1 e'.1 with hlt | heq' | hgt
    · have := W.nasc_distintos HS (k := e.1) (k' := e'.1) hlt e'.2 i i' (hpend e' i' hb2)
      rw [← harr, ← harr] at this
      exact absurd heq this
    · have hee : e = e' := Fin.ext heq'
      subst hee
      have h1 := W.arr_int (k := e.1) e.2 i
      have h2 := W.arr_int (k := e.1) e.2 i'
      rw [← harr] at h1 h2
      rw [heq] at h1
      have hii : i = i' := int_unico HS h1 h2
      rw [hii]
    · have := W.nasc_distintos HS (k := e'.1) (k' := e.1) hgt e.2 i' i (hpend e i hb1)
      rw [← harr, ← harr] at this
      exact absurd heq.symm this

/-! ## 3. Os nascimentos com os pesos verdadeiro e médio -/

open Classical in
/-- **O peso verdadeiro** de um passeio de vetores `G(v₀)w_j`: o indicador da divisibilidade
`p | x₀·w₁ + x̄₀·w₂` em cada nascimento. -/
theorem NasG_verd {v₀ : ℕ × ℕ} (hx : 1 ≤ v₀.1) (hcop : Nat.Coprime v₀.1 v₀.2) {Dd : ℝ} {N : ℕ}
    (f : Fin (N + 1) → O.estadosL Dd) (g : Fin N → (O.J → Fin (O.nA + 1)))
    (w : Fin (N + 1) → ℤ × ℤ) (hw : ∀ j, relV v₀ (f j).1.1 = w j) :
    O.NasG bwVerd v₀ f g = if ∀ b ∈ bornS (fun j => (f j).1.2) g,
      (prB (fun j => (f j).1.2) g b : ℤ) ∣ (v₀.1 : ℤ) * (dirB w b).1 + (x0V v₀ : ℤ) * (dirB w b).2
      then 1 else 0 := by
  rw [NasG_born]
  unfold bwVerd
  rw [Finset.prod_boole]
  congr 1
  apply propext
  refine forall_congr' (fun b => imp_congr_right (fun _ => ?_))
  rcases b with ⟨i, j⟩ | ⟨e, i⟩
  · simp only [Sum.elim_inl, dirB]
    rw [mul_one, mul_zero, add_zero]
    exact Int.natCast_dvd_natCast.symm
  · simp only [Sum.elim_inr, dirB]
    have e1 := x_rel hx hcop (f e.succ).1.1
    have e2 := hw e.succ
    unfold relV at e2
    rw [Int.natCast_dvd_natCast.symm, e1, ← e2]

theorem NasG_medio {Dd : ℝ} {N : ℕ} (v₀ : ℕ × ℕ) (f : Fin (N + 1) → O.estadosL Dd)
    (g : Fin N → (O.J → Fin (O.nA + 1))) :
    O.NasG bwMedio v₀ f g = ∏ b ∈ bornS (fun j => (f j).1.2) g,
      (1 / ((prB (fun j => (f j).1.2) g b : ℝ) + 1)) := by
  rw [NasG_born]
  rfl

/-! ## 4. Os nascimentos na linguagem da Cor. 10.1 -/

section Cor

variable {N : ℕ} {t : Fin (N + 1) → (O.J → Fin (O.nA + 1) → ℕ)} {g : Fin N → (O.J → Fin (O.nA + 1))}
  (w : Fin (N + 1) → ℤ × ℤ)

theorem divP_psH (hinj : Set.InjOn (prB t g) (bornS t g)) (v₀ : ℕ × ℕ) :
    divP (psH t g) (uH t g w) v₀ ↔ ∀ b ∈ bornS t g,
      (prB t g b : ℤ) ∣ (v₀.1 : ℤ) * (dirB w b).1 + (x0V v₀ : ℤ) * (dirB w b).2 := by
  classical
  unfold divP psH
  have key : ∀ b ∈ bornS t g, uH t g w (prB t g b) = dirB w b := by
    intro b hb
    have hex : ∃ b' ∈ bornS t g, prB t g b' = prB t g b := ⟨b, hb, rfl⟩
    unfold uH
    rw [dif_pos hex]
    have hs := Classical.choose_spec hex
    rw [hinj hs.1 hb hs.2]
  constructor
  · intro h b hb
    have := h (prB t g b) (Finset.mem_image_of_mem _ hb)
    rwa [key b hb] at this
  · intro h p hp
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hp
    rw [key b hb]
    exact h b hb

theorem prod_psH (hinj : Set.InjOn (prB t g) (bornS t g)) :
    ∏ p ∈ psH t g, (1 / ((p : ℝ) + 1)) = ∏ b ∈ bornS t g, (1 / ((prB t g b : ℝ) + 1)) := by
  unfold psH
  rw [Finset.prod_image (fun b hb b' hb' h => hinj hb hb' h)]

theorem psH_primo (ht : ∀ j, t j ∈ O.Tup (O.nA + 1)) : ∀ p ∈ psH t g, p.Prime := by
  intro p hp
  unfold psH at hp
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hp
  rcases b with ⟨i, j⟩ | ⟨e, i⟩
  · exact prime_of_mem_Pint (((mem_Tup.mp (ht 0)) i).1 j)
  · exact prime_of_mem_Pint (((mem_Tup.mp (ht e.succ)) i).1 (g e i))

theorem uH_prim (ht : ∀ j, t j ∈ O.Tup (O.nA + 1)) (hw : ∀ j, Int.gcd (w j).1 (w j).2 = 1) :
    ∀ p ∈ psH t g, ¬ ((p : ℤ) ∣ (uH t g w p).1 ∧ (p : ℤ) ∣ (uH t g w p).2) := by
  classical
  intro p hp ⟨h1, h2⟩
  have hpr := psH_primo ht p hp
  have hp1 : ¬ ((p : ℤ) ∣ 1) := by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    have : p = 1 := by exact_mod_cast this
    exact hpr.one_lt.ne' this
  unfold uH at h1 h2
  split_ifs at h1 h2 with hex
  · set b := Classical.choose hex
    rcases hb : b with ⟨i, j⟩ | ⟨e, i⟩
    · rw [hb] at h1
      simp only [dirB, Sum.elim_inl] at h1
      exact hp1 h1
    · rw [hb] at h1 h2
      simp only [dirB, Sum.elim_inr] at h1 h2
      have hbz := Int.gcd_eq_gcd_ab (w e.succ).1 (w e.succ).2
      rw [hw e.succ] at hbz
      apply hp1
      rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, hbz]
      exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  · exact hp1 h1

end Cor

end DadosOp

end H1Lichtman

#print axioms H1Lichtman.DadosOp.NasG_born
#print axioms H1Lichtman.DadosOp.born_inj
#print axioms H1Lichtman.DadosOp.NasG_verd
#print axioms H1Lichtman.DadosOp.divP_psH
#print axioms H1Lichtman.DadosOp.uH_prim
