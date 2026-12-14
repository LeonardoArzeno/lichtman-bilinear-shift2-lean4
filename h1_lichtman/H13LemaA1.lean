/-
# O Lema A.1 de Lü–Wang–Wu (enunciado do artigo, como hipótese) e a Corolário 10.1 de Lichtman
#   a partir dele   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3". Troca a hipótese própria `Cor101` (Corolário 10.1 de
  Lichtman, usada no Lema 9.4) pelo Lema A.1 de Lü–Wang–Wu, com o enunciado do artigo deles.

DEFINIÇÕES
  cA v, dA v     = c e d da completação normalizada g = (u c; v d) ∈ SL₂(ℤ) de (u, v), 0 ≤ c < u
                   (Lü–Wang–Wu, Lema A.1): c = −v⁻¹ mod u, d = (1 + c·v)/u.
  congrA g₀ v    : g ≡ g₀ (mod S), entrada por entrada, para g₀ ∈ SL₂(ℤ/Sℤ).
  contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃
                 = #{(u, v) primitivos : u/A ∈ [a₁, b₁], v/B₀ ∈ [a₂, b₂], c/u ∈ [a₃, b₃],
                     g ≡ g₀ (mod S)}.
  LemaA1 C       : para A, B₀ ≥ 2, S ≥ 1 livre de quadrados, g₀ ∈ SL₂(ℤ/Sℤ), [a₁, b₁], [a₂, b₂] ⊆ [1, 16],
                   [a₃, b₃] ⊆ [0, 1]:
                   |contaA1 − A·B₀·(b₁−a₁)(b₂−a₂)(b₃−a₃)·(6/π²)/|SL₂(ℤ/Sℤ)||
                       ≤ C·A·B₀·S²·min(A, B₀)^{−1/100}
                   ((A.1) de Lü–Wang–Wu com intervalos fechados; 6/π² = 1/ζ(2)).
  clsA S v       = a classe de g mod S.
  Sps ps         = ∏_{p∈ps} p;  eCRT = o isomorfismo chinês ℤ/Sℤ ≅ ∏_p ℤ/pℤ (Mathlib `ZMod.prodEquivPi`).
  retaP, classesC = as classes g₀ cuja primeira linha (x, c) cumpre x·(u₁+u₂) − c·u₂ ≡ 0 (mod p) para
                   p ∈ ps; como x₀ = x − c, é a reta prescrita p | x·u₁ + x₀·u₂ da `Cor101`.

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `det_A`, `cA_add_x0V`, `cA_div` : det g = 1; c + x₀ = x (x ≥ 2); c/x = 1 − r_v.
  * `card_fibra`, `card_SL_linha` : uma linha unimodular de (ℤ/Sℤ)² tem exatamente S completações em
    SL₂(ℤ/Sℤ); logo #{g : P(primeira linha)} = S·#{linhas unimodulares com P}.
  * `card_CRT` : #{x ∈ (ℤ/Sℤ)² : Q_p(x mod p) para todo p} = ∏_p #Q_p.
  * `card_nao_nulo`, `card_reta` : F_p² tem p² − 1 pontos não nulos; uma reta tem p − 1.
  * `card_SL_Sps` : |SL₂(ℤ/Sℤ)| = S·∏_p (p² − 1);  `card_classesC` : #C = S·∏_p (p − 1);
    `razao_classes` : #C/|SL₂(ℤ/Sℤ)| = ∏_{p∈ps} 1/(p+1).
  * `contaCor_decomp` : contaCor = Σ_{g₀ ∈ C} contaA1(g₀), com o intervalo de r trocado por 1 − I₃.
  * `cor101_de_lemaA1` : LemaA1 C e C ≥ 0 ⟹ Cor101 C (1/100).

HIPÓTESES (não provadas aqui)
  * nenhuma; `LemaA1` é uma definição (entra como hipótese no enunciado de `cor101_de_lemaA1`).

DE ONDE VÊM AS HIPÓTESES
  * `LemaA1 C` é o Lema A.1 de Lü–Wang–Wu (arXiv 2610.20242, Apêndice A, (A.1)), que eles provam com
    somas de Kloosterman e o argumento de [11, Lema 3.3] do artigo deles; aqui o enunciado pede só
    intervalos fechados, que são um caso particular do deles.
-/
import H13Cor101
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Tactic

open Finset

namespace H1Lichtman

/-! ## 1. A completação normalizada de Lü–Wang–Wu -/

/-- `c` da completação normalizada `g = (u c; v d)`: `0 ≤ c < u`, `u | c·v + 1`. -/
noncomputable def cA (v : ℕ × ℕ) : ℕ := (-((v.2 : ZMod v.1)⁻¹)).val

/-- `d = (1 + c·v)/u`. -/
noncomputable def dA (v : ℕ × ℕ) : ℤ := (1 + (cA v : ℤ) * v.2) / v.1

theorem cA_lt {v : ℕ × ℕ} (hx : 1 ≤ v.1) : cA v < v.1 := by
  have : NeZero v.1 := ⟨by omega⟩
  exact ZMod.val_lt _

theorem cA_dvd {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    (v.1 : ℤ) ∣ 1 + (cA v : ℤ) * v.2 := by
  have : NeZero v.1 := ⟨by omega⟩
  unfold cA
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [ZMod.natCast_zmod_val, neg_mul, mul_comm ((v.2 : ZMod v.1)⁻¹),
    ZMod.coe_mul_inv_eq_one v.2 hcop.symm]
  ring

theorem det_A {v : ℕ × ℕ} (hx : 1 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    (v.1 : ℤ) * dA v - (cA v : ℤ) * v.2 = 1 := by
  unfold dA
  rw [Int.mul_ediv_cancel' (cA_dvd hx hcop)]
  ring

theorem cA_add_x0V {v : ℕ × ℕ} (hx : 2 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    cA v + x0V v = v.1 := by
  have : NeZero v.1 := ⟨by omega⟩
  have : Fact (1 < v.1) := ⟨by omega⟩
  have hne : ((v.2 : ZMod v.1)⁻¹) ≠ 0 := by
    intro h
    have h1 := ZMod.coe_mul_inv_eq_one v.2 hcop.symm
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  unfold cA x0V
  rw [ZMod.neg_val]
  simp only [hne, ↓reduceIte]
  have := ZMod.val_lt ((v.2 : ZMod v.1)⁻¹)
  omega

theorem cA_div {v : ℕ × ℕ} (hx : 2 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    (cA v : ℝ) / v.1 = 1 - rV v := by
  have h := cA_add_x0V hx hcop
  have hx0 : (0 : ℝ) < v.1 := by exact_mod_cast (show 0 < v.1 by omega)
  have h' : (cA v : ℝ) = v.1 - x0V v := by
    have : ((cA v + x0V v : ℕ) : ℝ) = v.1 := by exact_mod_cast h
    push_cast at this; linarith
  rw [rV_eq, h', sub_div, div_self hx0.ne']

/-! ## 2. O enunciado do Lema A.1 -/

/-- `g ≡ g₀ (mod S)`, entrada por entrada. -/
def congrA {S : ℕ} (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (v : ℕ × ℕ) : Prop :=
  (v.1 : ZMod S) = g₀ 0 0 ∧ (cA v : ZMod S) = g₀ 0 1 ∧ (v.2 : ZMod S) = g₀ 1 0 ∧
    (dA v : ZMod S) = g₀ 1 1

open Classical in
/-- A contagem de (A.1). -/
noncomputable def contaA1 (A B₀ : ℝ) (S : ℕ) (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S))
    (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) : ℕ :=
  ((Finset.Icc 1 ⌊16 * A⌋₊ ×ˢ Finset.Icc 1 ⌊16 * B₀⌋₊).filter (fun v : ℕ × ℕ =>
    Nat.Coprime v.1 v.2 ∧ a₁ ≤ (v.1 : ℝ) / A ∧ (v.1 : ℝ) / A ≤ b₁ ∧ a₂ ≤ (v.2 : ℝ) / B₀ ∧
    (v.2 : ℝ) / B₀ ≤ b₂ ∧ a₃ ≤ (cA v : ℝ) / v.1 ∧ (cA v : ℝ) / v.1 ≤ b₃ ∧ congrA g₀ v)).card

/-- **Lema A.1 de Lü–Wang–Wu** (arXiv 2610.20242, (A.1)), com constante `C`. -/
def LemaA1 (C : ℝ) : Prop :=
  ∀ (A B₀ : ℝ), 2 ≤ A → 2 ≤ B₀ → ∀ (S : ℕ) [NeZero S], Squarefree S →
    ∀ (g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) (a₁ b₁ a₂ b₂ a₃ b₃ : ℝ),
      1 ≤ a₁ → a₁ ≤ b₁ → b₁ ≤ 16 → 1 ≤ a₂ → a₂ ≤ b₂ → b₂ ≤ 16 → 0 ≤ a₃ → a₃ ≤ b₃ → b₃ ≤ 1 →
      |(contaA1 A B₀ S g₀ a₁ b₁ a₂ b₂ a₃ b₃ : ℝ) -
          A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) /
            (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod S)) : ℝ)|
        ≤ C * A * B₀ * (S : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ))

/-! ## 3. A classe mod S e as completações de uma linha -/

/-- A classe de `g` mod `S` (a identidade fora dos vetores com `det g = 1`). -/
noncomputable def clsA (S : ℕ) (v : ℕ × ℕ) : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) :=
  if h : (v.1 : ℤ) * dA v - (cA v : ℤ) * v.2 = 1 then
    Matrix.SpecialLinearGroup.mk
      !![(v.1 : ZMod S), (cA v : ZMod S); (v.2 : ZMod S), (dA v : ZMod S)] (by
      rw [Matrix.det_fin_two_of]
      have h' := congrArg (fun z : ℤ => (z : ZMod S)) h
      push_cast at h'
      exact h')
  else 1

theorem clsA_ent {S : ℕ} {v : ℕ × ℕ} (h : (v.1 : ℤ) * dA v - (cA v : ℤ) * v.2 = 1) :
    clsA S v 0 0 = v.1 ∧ clsA S v 0 1 = cA v ∧ clsA S v 1 0 = v.2 ∧
      clsA S v 1 1 = (dA v : ZMod S) := by
  unfold clsA
  simp [h]

theorem congrA_iff {S : ℕ} {g₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod S)} {v : ℕ × ℕ}
    (h : (v.1 : ℤ) * dA v - (cA v : ℤ) * v.2 = 1) : congrA g₀ v ↔ clsA S v = g₀ := by
  obtain ⟨e1, e2, e3, e4⟩ := clsA_ent (S := S) h
  rw [Matrix.SpecialLinearGroup.ext_iff]
  simp only [Fin.forall_fin_two]
  rw [e1, e2, e3, e4]
  unfold congrA
  tauto

theorem card_fibra {S : ℕ} [NeZero S] {a b c₀ d₀ : ZMod S} (h₀ : a * d₀ - b * c₀ = 1) :
    (Finset.univ.filter (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) =>
      g 0 0 = a ∧ g 0 1 = b)).card = S := by
  have hcard : (Finset.univ : Finset (ZMod S)).card = S := by
    rw [Finset.card_univ, ZMod.card]
  refine Eq.trans ?_ hcard
  symm
  refine Finset.card_bij'
    (fun k _ => Matrix.SpecialLinearGroup.mk !![a, b; c₀ + k * a, d₀ + k * b] (by
      rw [Matrix.det_fin_two_of]; linear_combination h₀))
    (fun g _ => (g 1 0 - c₀) * d₀ - (g 1 1 - d₀) * c₀) ?_ ?_ ?_ ?_
  · intro k _
    simp
  · intro g _
    exact Finset.mem_univ _
  · intro k _
    simp
    linear_combination k * h₀
  · intro g hg
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hg).2
    have hdet : a * g 1 1 - b * g 1 0 = 1 := by
      have := g.det_coe
      rw [Matrix.det_fin_two] at this
      rw [← h1, ← h2]; exact this
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j
    · simp [h1]
    · simp [h2]
    · simp
      linear_combination (g 1 0) * h₀ - c₀ * hdet
    · simp
      linear_combination (g 1 1) * h₀ - d₀ * hdet


/-! ## 4. Fibração pela primeira linha -/

/-- `#{g ∈ SL₂(ℤ/Sℤ) : P(primeira linha)} = S·#{linhas unimodulares com P}`. -/
theorem card_SL_linha {S : ℕ} [NeZero S] (P : ZMod S × ZMod S → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) =>
        P (g 0 0, g 0 1))).card
      = S * (Finset.univ.filter (fun x : ZMod S × ZMod S =>
          P x ∧ ∃ c d : ZMod S, x.1 * d - x.2 * c = 1)).card := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun g : Matrix.SpecialLinearGroup (Fin 2) (ZMod S) => (g 0 0, g 0 1))
    (t := Finset.univ.filter (fun x : ZMod S × ZMod S =>
          P x ∧ ∃ c d : ZMod S, x.1 * d - x.2 * c = 1))]
  · calc _ = ∑ _x ∈ Finset.univ.filter (fun x : ZMod S × ZMod S =>
          P x ∧ ∃ c d : ZMod S, x.1 * d - x.2 * c = 1), S := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          obtain ⟨hP, c, d, hcd⟩ := (Finset.mem_filter.mp hx).2
          rw [Finset.filter_filter]
          refine Eq.trans ?_ (card_fibra hcd)
          congr 1
          apply Finset.filter_congr
          intro g _
          constructor
          · rintro ⟨_, h⟩
            exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          · rintro ⟨h1, h2⟩
            have hx' : (g 0 0, g 0 1) = x := Prod.ext h1 h2
            exact ⟨hx' ▸ hP, hx'⟩
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  · intro g hg
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg).2, g 1 0, g 1 1, ?_⟩
    have := g.det_coe
    rw [Matrix.det_fin_two] at this
    exact this

/-! ## 5. O teorema chinês do resto para S = ∏_{p∈ps} p -/

/-- `S = ∏_{p∈ps} p`, como produto sobre o tipo `ps`. -/
abbrev Sps (ps : Finset ℕ) : ℕ := ∏ i : ps, (i : ℕ)

theorem cop_ps {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) :
    Pairwise (Function.onFun Nat.Coprime fun i : ps => (i : ℕ)) := by
  intro i j hij
  exact (Nat.coprime_primes (hps i i.2) (hps j j.2)).mpr (fun h => hij (Subtype.ext h))

theorem squarefree_Sps {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) : Squarefree (Sps ps) := by
  unfold Sps
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hps i i.2) (hps j j.2)).mpr (fun h => hij (Subtype.ext h)))
  · intro i _
    exact (hps i i.2).prime.squarefree

/-- O isomorfismo chinês `ℤ/Sℤ ≅ ∏_{p∈ps} ℤ/pℤ`. -/
noncomputable def eCRT (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ZMod (Sps ps) ≃+* Π i : ps, ZMod (i : ℕ) :=
  ZMod.prodEquivPi (fun i : ps => (i : ℕ)) (cop_ps hps)

theorem eCRT_natCast {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) (n : ℕ) (i : ps) :
    eCRT ps hps (n : ZMod (Sps ps)) i = (n : ZMod (i : ℕ)) := by
  unfold eCRT
  rw [ZMod.prodEquivPi_apply, map_natCast]

/-- O isomorfismo nos pares. -/
noncomputable def e2CRT (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) :
    ZMod (Sps ps) × ZMod (Sps ps) ≃ (Π i : ps, ZMod (i : ℕ) × ZMod (i : ℕ)) where
  toFun x i := (eCRT ps hps x.1 i, eCRT ps hps x.2 i)
  invFun f := ((eCRT ps hps).symm (fun i => (f i).1), (eCRT ps hps).symm (fun i => (f i).2))
  left_inv x := by
    refine Prod.ext ?_ ?_
    · exact (eCRT ps hps).symm_apply_apply x.1
    · exact (eCRT ps hps).symm_apply_apply x.2
  right_inv f := by
    funext i
    simp

/-- Contagem por coordenadas: `#{x : ∀ p, Q_p(x mod p)} = ∏_p #Q_p`. -/
theorem card_CRT {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    [∀ i : ps, NeZero (i : ℕ)]
    (Q : ∀ i : ps, ZMod (i : ℕ) × ZMod (i : ℕ) → Prop) [∀ i, DecidablePred (Q i)] :
    (Finset.univ.filter (fun x : ZMod (Sps ps) × ZMod (Sps ps) =>
        ∀ i : ps, Q i (eCRT ps hps x.1 i, eCRT ps hps x.2 i))).card
      = ∏ i : ps, (Finset.univ.filter (Q i)).card := by
  rw [← Fintype.card_subtype]
  rw [Finset.prod_congr rfl (fun i _ => (Fintype.card_subtype (Q i)).symm), ← Fintype.card_pi]
  exact Fintype.card_congr ((Equiv.subtypeEquiv
    (q := fun f : (Π i : ps, ZMod (i : ℕ) × ZMod (i : ℕ)) => ∀ i, Q i (f i))
    (e2CRT ps hps) (fun x => Iff.rfl)).trans Equiv.subtypePiEquivPi)

/-! ## 6. Contagens em F_p -/

theorem card_nao_nulo (p : ℕ) [Fact p.Prime] :
    (Finset.univ.filter (fun y : ZMod p × ZMod p => y ≠ 0)).card = p * p - 1 := by
  rw [Finset.filter_ne' Finset.univ (0 : ZMod p × ZMod p),
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod, ZMod.card]

/-- Os pontos não nulos de uma reta `y₁·n₁ − y₂·n₂ = 0` de F_p²: p − 1. -/
theorem card_reta (p : ℕ) [Fact p.Prime] (n₁ n₂ : ZMod p) (hn : ¬ (n₁ = 0 ∧ n₂ = 0)) :
    (Finset.univ.filter (fun y : ZMod p × ZMod p => y ≠ 0 ∧ y.1 * n₁ - y.2 * n₂ = 0)).card
      = p - 1 := by
  have hcard : (Finset.univ.erase (0 : ZMod p)).card = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  refine Eq.trans ?_ hcard
  symm
  by_cases h2 : n₂ = 0
  · have h1 : n₁ ≠ 0 := fun h => hn ⟨h, h2⟩
    refine Finset.card_bij' (fun β _ => ((0 : ZMod p), β)) (fun y _ => y.2) ?_ ?_ ?_ ?_
    · intro β hβ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by rw [h2]; ring⟩
      intro h
      exact (Finset.mem_erase.mp hβ).1 (congrArg Prod.snd h)
    · intro y hy
      obtain ⟨hy0, hy1⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      apply hy0
      have e1 : y.1 * n₁ = 0 := by rw [h2, mul_zero, sub_zero] at hy1; exact hy1
      have e2 : y.1 = 0 := (mul_eq_zero.mp e1).resolve_right h1
      exact Prod.ext e2 h
    · intro β _
      rfl
    · intro y hy
      obtain ⟨_, hy1⟩ := (Finset.mem_filter.mp hy).2
      have e1 : y.1 * n₁ = 0 := by rw [h2, mul_zero, sub_zero] at hy1; exact hy1
      have e2 : y.1 = 0 := (mul_eq_zero.mp e1).resolve_right h1
      exact Prod.ext e2.symm rfl
  · refine Finset.card_bij' (fun α _ => (α, α * n₁ * n₂⁻¹)) (fun y _ => y.1) ?_ ?_ ?_ ?_
    · intro α hα
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, ?_⟩
      · intro h
        exact (Finset.mem_erase.mp hα).1 (congrArg Prod.fst h)
      · rw [mul_assoc (α * n₁), inv_mul_cancel₀ h2, mul_one, sub_self]
    · intro y hy
      obtain ⟨hy0, hy1⟩ := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro h
      apply hy0
      have e1 : y.2 * n₂ = 0 := by
        rw [h, zero_mul, zero_sub, neg_eq_zero] at hy1; exact hy1
      have e2 : y.2 = 0 := (mul_eq_zero.mp e1).resolve_right h2
      exact Prod.ext h e2
    · intro α _
      rfl
    · intro y hy
      obtain ⟨_, hy1⟩ := (Finset.mem_filter.mp hy).2
      have e1 : y.2 = y.1 * n₁ * n₂⁻¹ := by
        have : y.2 * n₂ = y.1 * n₁ := by linear_combination -hy1
        rw [← this, mul_assoc, mul_inv_cancel₀ h2, mul_one]
      exact Prod.ext rfl e1.symm

/-- Linha unimodular mod S ⟺ não nula mod cada p. -/
theorem unimod_iff {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) (a b : ZMod (Sps ps)) :
    (∃ c d : ZMod (Sps ps), a * d - b * c = 1) ↔
      ∀ i : ps, (eCRT ps hps a i, eCRT ps hps b i) ≠ 0 := by
  constructor
  · rintro ⟨c, d, h⟩ i hi
    have : Fact (i : ℕ).Prime := ⟨hps i i.2⟩
    have h' := congrArg (fun z => eCRT ps hps z i) h
    simp only [map_sub, map_mul, map_one, Pi.sub_apply, Pi.mul_apply, Pi.one_apply] at h'
    rw [Prod.mk_eq_zero] at hi
    rw [hi.1, hi.2, zero_mul, zero_mul, sub_zero] at h'
    exact zero_ne_one h'
  · intro h
    have hloc : ∀ i : ps, ∃ cd : ZMod (i : ℕ) × ZMod (i : ℕ),
        eCRT ps hps a i * cd.2 - eCRT ps hps b i * cd.1 = 1 := by
      intro i
      have : Fact (i : ℕ).Prime := ⟨hps i i.2⟩
      by_cases ha : eCRT ps hps a i = 0
      · have hb : eCRT ps hps b i ≠ 0 := fun hb => h i (Prod.mk_eq_zero.mpr ⟨ha, hb⟩)
        refine ⟨(-(eCRT ps hps b i)⁻¹, 0), ?_⟩
        simp only [mul_zero, zero_sub, mul_neg, neg_neg]
        exact mul_inv_cancel₀ hb
      · refine ⟨(0, (eCRT ps hps a i)⁻¹), ?_⟩
        simp only [mul_zero, sub_zero]
        exact mul_inv_cancel₀ ha
    choose cd hcd using hloc
    refine ⟨(eCRT ps hps).symm (fun i => (cd i).1), (eCRT ps hps).symm (fun i => (cd i).2), ?_⟩
    apply (eCRT ps hps).injective
    funext i
    simp only [map_sub, map_mul, map_one, RingEquiv.apply_symm_apply, Pi.sub_apply, Pi.mul_apply,
      Pi.one_apply]
    exact hcd i

/-! ## 7. As classes com as retas prescritas -/

/-- A condição de reta na primeira linha (x, c): `x·(u₁ + u₂) − c·u₂ ≡ 0 (mod p)` para p ∈ ps. -/
abbrev retaP (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (u : ℕ → ℤ × ℤ)
    (x : ZMod (Sps ps) × ZMod (Sps ps)) : Prop :=
  ∀ i : ps, eCRT ps hps x.1 i * (((u i).1 + (u i).2 : ℤ) : ZMod (i : ℕ)) -
    eCRT ps hps x.2 i * (((u i).2 : ℤ) : ZMod (i : ℕ)) = 0

/-- As classes `g₀ ∈ SL₂(ℤ/Sℤ)` com as retas prescritas. -/
noncomputable def classesC (ps : Finset ℕ) (hps : ∀ p ∈ ps, p.Prime) (u : ℕ → ℤ × ℤ)
    [NeZero (Sps ps)] : Finset (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps))) :=
  Finset.univ.filter (fun g => retaP ps hps u (g 0 0, g 0 1))

theorem card_SL_Sps {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    [∀ i : ps, NeZero (i : ℕ)] :
    Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps)))
      = Sps ps * ∏ i : ps, ((i : ℕ) * (i : ℕ) - 1) := by
  have h := card_SL_linha (S := Sps ps) (fun _ => True)
  rw [Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ] at h
  rw [h]
  congr 1
  have hfil : Finset.univ.filter (fun x : ZMod (Sps ps) × ZMod (Sps ps) =>
        True ∧ ∃ c d : ZMod (Sps ps), x.1 * d - x.2 * c = 1)
      = Finset.univ.filter (fun x : ZMod (Sps ps) × ZMod (Sps ps) =>
          ∀ i : ps, (eCRT ps hps x.1 i, eCRT ps hps x.2 i) ≠ 0) := by
    apply Finset.filter_congr
    intro x _
    rw [true_and, unimod_iff hps]
  rw [hfil, card_CRT hps (fun _ y => y ≠ 0)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have : Fact (i : ℕ).Prime := ⟨hps i i.2⟩
  exact card_nao_nulo (i : ℕ)

theorem card_classesC {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    [∀ i : ps, NeZero (i : ℕ)] (u : ℕ → ℤ × ℤ)
    (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2)) :
    (classesC ps hps u).card = Sps ps * ∏ i : ps, ((i : ℕ) - 1) := by
  unfold classesC
  rw [card_SL_linha (retaP ps hps u)]
  congr 1
  have hfil : Finset.univ.filter (fun x => retaP ps hps u x ∧
        ∃ c d : ZMod (Sps ps), x.1 * d - x.2 * c = 1)
      = Finset.univ.filter (fun x : ZMod (Sps ps) × ZMod (Sps ps) => ∀ i : ps,
          ((eCRT ps hps x.1 i, eCRT ps hps x.2 i) ≠ 0 ∧
            (eCRT ps hps x.1 i, eCRT ps hps x.2 i).1 *
                (((u i).1 + (u i).2 : ℤ) : ZMod (i : ℕ)) -
              (eCRT ps hps x.1 i, eCRT ps hps x.2 i).2 * (((u i).2 : ℤ) : ZMod (i : ℕ)) = 0)) := by
    apply Finset.filter_congr
    intro x _
    rw [unimod_iff hps]
    constructor
    · rintro ⟨h1, h2⟩ i
      exact ⟨h2 i, h1 i⟩
    · intro h
      exact ⟨fun i => (h i).2, fun i => (h i).1⟩
  rw [hfil, card_CRT hps (fun i y => y ≠ 0 ∧ y.1 * (((u i).1 + (u i).2 : ℤ) : ZMod (i : ℕ)) -
      y.2 * (((u i).2 : ℤ) : ZMod (i : ℕ)) = 0)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have : Fact (i : ℕ).Prime := ⟨hps i i.2⟩
  refine card_reta (i : ℕ) _ _ ?_
  rintro ⟨h1, h2⟩
  apply hu i i.2
  have d2 : ((i : ℕ) : ℤ) ∣ (u i).2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h2
  have d12 : ((i : ℕ) : ℤ) ∣ (u i).1 + (u i).2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h1
  exact ⟨by simpa using dvd_sub d12 d2, d2⟩

/-- A densidade das classes: `#C/|SL₂(ℤ/Sℤ)| = ∏_{p∈ps} 1/(p+1)`. -/
theorem razao_classes {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    [∀ i : ps, NeZero (i : ℕ)] (u : ℕ → ℤ × ℤ)
    (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2)) :
    ((classesC ps hps u).card : ℝ) /
        (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps))) : ℝ)
      = ∏ p ∈ ps, 1 / ((p : ℝ) + 1) := by
  have hS0 : ((Sps ps : ℕ) : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne (Sps ps)
  rw [card_classesC hps u hu, card_SL_Sps hps, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ hS0, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib,
    ← Finset.prod_coe_sort ps (fun p : ℕ => 1 / ((p : ℝ) + 1))]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hi2 : 2 ≤ (i : ℕ) := (hps i i.2).two_le
  have hi2' : (2 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast hi2
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by nlinarith), Nat.cast_mul, Nat.cast_one]
  have hd1 : ((i : ℕ) : ℝ) * ((i : ℕ) : ℝ) - 1 ≠ 0 := by nlinarith
  have hd2 : ((i : ℕ) : ℝ) + 1 ≠ 0 := by linarith
  rw [div_eq_div_iff hd1 hd2]
  ring

theorem card_classesC_le {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    [∀ i : ps, NeZero (i : ℕ)] (u : ℕ → ℤ × ℤ)
    (hu : ∀ p ∈ ps, ¬ ((p : ℤ) ∣ (u p).1 ∧ (p : ℤ) ∣ (u p).2)) :
    ((classesC ps hps u).card : ℝ) ≤ ((Sps ps : ℕ) : ℝ) ^ 2 := by
  have h : (classesC ps hps u).card ≤ Sps ps * Sps ps := by
    rw [card_classesC hps u hu]
    apply Nat.mul_le_mul_left
    unfold Sps
    exact Finset.prod_le_prod₀ (fun i _ => Nat.zero_le _) (fun i _ => Nat.sub_le _ _)
  rw [sq]
  exact_mod_cast h

/-! ## 8. A Corolário 10.1 a partir do Lema A.1 -/

/-- A reta em p na linguagem de Lichtman (`p | x·u₁ + x₀·u₂`) e na da completação de LWW. -/
theorem reta_iff {v : ℕ × ℕ} (hx : 2 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) (p : ℕ) [NeZero p]
    (u₁ u₂ : ℤ) :
    (p : ℤ) ∣ (v.1 : ℤ) * u₁ + (x0V v : ℤ) * u₂ ↔
      (v.1 : ZMod p) * ((u₁ + u₂ : ℤ) : ZMod p) - (cA v : ZMod p) * ((u₂ : ℤ) : ZMod p) = 0 := by
  have h := cA_add_x0V hx hcop
  have hz : (x0V v : ℤ) = v.1 - cA v := by omega
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hz]
  push_cast
  constructor
  · intro hh; linear_combination hh
  · intro hh; linear_combination hh

theorem linha_classe {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime) [NeZero (Sps ps)]
    (u : ℕ → ℤ × ℤ) {v : ℕ × ℕ} (hx : 2 ≤ v.1) (hcop : Nat.Coprime v.1 v.2) :
    clsA (Sps ps) v ∈ classesC ps hps u ↔
      ∀ p ∈ ps, (p : ℤ) ∣ (v.1 : ℤ) * (u p).1 + (x0V v : ℤ) * (u p).2 := by
  have hdet := det_A (by omega) hcop
  obtain ⟨e1, e2, -, -⟩ := clsA_ent (S := Sps ps) hdet
  unfold classesC
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, retaP]
  rw [e1, e2]
  simp only [eCRT_natCast hps]
  constructor
  · intro h p hp
    have : NeZero p := ⟨(hps p hp).ne_zero⟩
    exact (reta_iff hx hcop p _ _).mpr (h ⟨p, hp⟩)
  · intro h i
    have : NeZero (i : ℕ) := ⟨(hps i i.2).ne_zero⟩
    exact (reta_iff hx hcop i _ _).mp (h i i.2)

/-- A contagem da Cor. 10.1 é a soma das contagens do Lema A.1 sobre as classes com as retas. -/
theorem contaCor_decomp {A B₀ : ℝ} (hA : 2 ≤ A) {ps : Finset ℕ} (hps : ∀ p ∈ ps, p.Prime)
    [NeZero (Sps ps)] (u : ℕ → ℤ × ℤ) {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h1 : 1 ≤ a₁) :
    contaCor A B₀ ps u a₁ b₁ a₂ b₂ a₃ b₃ =
      ∑ g ∈ classesC ps hps u, contaA1 A B₀ (Sps ps) g a₁ b₁ a₂ b₂ (1 - b₃) (1 - a₃) := by
  have hx2 : ∀ v : ℕ × ℕ, a₁ ≤ (v.1 : ℝ) / A → 2 ≤ v.1 := by
    intro v hv
    have hA0 : (0 : ℝ) < A := by linarith
    have h' : A ≤ (v.1 : ℝ) := by
      have := (le_div_iff₀ hA0).mp (h1.trans hv)
      linarith
    have : (2 : ℝ) ≤ v.1 := by linarith
    exact_mod_cast this
  unfold contaCor
  rw [Finset.card_eq_sum_card_fiberwise (f := clsA (Sps ps)) (t := classesC ps hps u)]
  · refine Finset.sum_congr rfl (fun g hg => ?_)
    unfold contaA1
    rw [Finset.filter_filter]
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hv, ⟨hcop, ha1, hb1, ha2, hb2, ha3, hb3, _⟩, hcls⟩
      have hx := hx2 v ha1
      have hc := cA_div hx hcop
      have hdet := det_A (by omega) hcop
      refine ⟨hv, hcop, ha1, hb1, ha2, hb2, by rw [hc]; linarith, by rw [hc]; linarith,
        (congrA_iff hdet).mpr hcls⟩
    · rintro ⟨hv, hcop, ha1, hb1, ha2, hb2, ha3, hb3, hcg⟩
      have hx := hx2 v ha1
      have hc := cA_div hx hcop
      have hdet := det_A (by omega) hcop
      have hcls := (congrA_iff hdet).mp hcg
      rw [hc] at ha3 hb3
      refine ⟨hv, ⟨hcop, ha1, hb1, ha2, hb2, by linarith, by linarith, ?_⟩, hcls⟩
      rw [← linha_classe hps u hx hcop, hcls]
      exact hg
  · intro v hv
    obtain ⟨hcop, ha1, _, _, _, _, _, hlin⟩ := (Finset.mem_filter.mp hv).2
    exact (linha_classe hps u (hx2 v ha1) hcop).mpr hlin

/-- **A Corolário 10.1 de Lichtman a partir do Lema A.1 de Lü–Wang–Wu** (com θ = 1/100). -/
theorem cor101_de_lemaA1 {C : ℝ} (hA1 : LemaA1 C) (hC0 : 0 ≤ C) : Cor101 C (1 / 100) := by
  intro A B₀ hA hB ps hps u hu a₁ b₁ a₂ b₂ a₃ b₃ h1 h2 h3 h4 h5 h6 h7 h8 h9
  have : NeZero (Sps ps) := ⟨Finset.prod_ne_zero_iff.mpr (fun i _ => (hps i i.2).ne_zero)⟩
  have : ∀ i : ps, NeZero (i : ℕ) := fun i => ⟨(hps i i.2).ne_zero⟩
  have hsq := squarefree_Sps hps
  have hcard0 : (0 : ℝ) < (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps))) : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hm0 : (0 : ℝ) < (min A B₀) ^ (-(1 / 100 : ℝ)) :=
    Real.rpow_pos_of_pos (lt_min (by linarith) (by linarith)) _
  have hE0 : 0 ≤ C * A * B₀ * ((Sps ps : ℕ) : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
    have : 0 ≤ C * A * B₀ := by
      have := mul_nonneg (mul_nonneg hC0 (by linarith : (0 : ℝ) ≤ A)) (by linarith : (0 : ℝ) ≤ B₀)
      exact this
    positivity
  have hcl : ∀ g ∈ classesC ps hps u,
      |(contaA1 A B₀ (Sps ps) g a₁ b₁ a₂ b₂ (1 - b₃) (1 - a₃) : ℝ) -
          A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) /
            (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps))) : ℝ)|
        ≤ C * A * B₀ * ((Sps ps : ℕ) : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
    intro g _
    have h := hA1 A B₀ hA hB (Sps ps) hsq g a₁ b₁ a₂ b₂ (1 - b₃) (1 - a₃) h1 h2 h3 h4 h5 h6
      (by linarith) (by linarith) (by linarith)
    have e : (1 - a₃) - (1 - b₃) = b₃ - a₃ := by ring
    rw [e] at h
    exact h
  have hrat := razao_classes hps u hu
  have hCle := card_classesC_le hps u hu
  have hSps : ((Sps ps : ℕ) : ℝ) = ∏ p ∈ ps, (p : ℝ) := by
    unfold Sps
    rw [Nat.cast_prod]
    exact Finset.prod_coe_sort ps (fun p : ℕ => (p : ℝ))
  have hS1 : (1 : ℝ) ≤ ((Sps ps : ℕ) : ℝ) := by
    have : 1 ≤ Sps ps := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
    exact_mod_cast this
  rw [contaCor_decomp hA hps u h1, Nat.cast_sum]
  set M := A * B₀ * (b₁ - a₁) * (b₂ - a₂) * (b₃ - a₃) * (6 / Real.pi ^ 2) with hM
  set cS := (Fintype.card (Matrix.SpecialLinearGroup (Fin 2) (ZMod (Sps ps))) : ℝ) with hcS
  set E₁ := C * A * B₀ * ((Sps ps : ℕ) : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)) with hE₁
  have hsum : M * ∏ p ∈ ps, (1 / ((p : ℝ) + 1)) = ∑ _g ∈ classesC ps hps u, M / cS := by
    rw [Finset.sum_const, nsmul_eq_mul, ← hrat]
    field_simp
  rw [hsum, ← Finset.sum_sub_distrib]
  calc |∑ g ∈ classesC ps hps u,
          ((contaA1 A B₀ (Sps ps) g a₁ b₁ a₂ b₂ (1 - b₃) (1 - a₃) : ℝ) - M / cS)|
      ≤ ∑ g ∈ classesC ps hps u,
          |(contaA1 A B₀ (Sps ps) g a₁ b₁ a₂ b₂ (1 - b₃) (1 - a₃) : ℝ) - M / cS| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ classesC ps hps u, E₁ := Finset.sum_le_sum hcl
    _ = ((classesC ps hps u).card : ℝ) * E₁ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((Sps ps : ℕ) : ℝ) ^ 2 * E₁ := mul_le_mul_of_nonneg_right hCle hE0
    _ ≤ C * A * B₀ * (∏ p ∈ ps, (p : ℝ)) ^ 5 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
        rw [← hSps, hE₁]
        have hCAB : 0 ≤ C * A * B₀ * (min A B₀) ^ (-(1 / 100 : ℝ)) := by
          have : 0 ≤ C * A * B₀ :=
            mul_nonneg (mul_nonneg hC0 (by linarith)) (by linarith)
          positivity
        have hpow : ((Sps ps : ℕ) : ℝ) ^ 4 ≤ ((Sps ps : ℕ) : ℝ) ^ 5 :=
          pow_le_pow_right₀ hS1 (by norm_num)
        have := mul_le_mul_of_nonneg_left hpow hCAB
        calc ((Sps ps : ℕ) : ℝ) ^ 2 *
              (C * A * B₀ * ((Sps ps : ℕ) : ℝ) ^ 2 * (min A B₀) ^ (-(1 / 100 : ℝ)))
            = C * A * B₀ * (min A B₀) ^ (-(1 / 100 : ℝ)) * ((Sps ps : ℕ) : ℝ) ^ 4 := by ring
          _ ≤ C * A * B₀ * (min A B₀) ^ (-(1 / 100 : ℝ)) * ((Sps ps : ℕ) : ℝ) ^ 5 := this
          _ = C * A * B₀ * ((Sps ps : ℕ) : ℝ) ^ 5 * (min A B₀) ^ (-(1 / 100 : ℝ)) := by ring

end H1Lichtman

#print axioms H1Lichtman.card_SL_linha
#print axioms H1Lichtman.card_CRT
#print axioms H1Lichtman.razao_classes
#print axioms H1Lichtman.contaCor_decomp
#print axioms H1Lichtman.cor101_de_lemaA1
