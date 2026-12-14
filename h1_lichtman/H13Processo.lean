/-
# Processos com escolhas: expansão em histórias e normas iteradas   (13/12/2026)

PEDIDO A QUE RESPONDE
  Leo, 13/12/2026: "continue a etapa 1.3" / "continue até terminar". Camada abstrata do §11 de
  Lichtman: um produto de N operadores de transição (com escolhas em cada aresta) expandido como soma
  sobre histórias, e a cota do produto pelas normas das arestas na norma L²(m).

DEFINIÇÕES
  σ (estados, finito), Ch (escolhas, finito), K e s c s' (transição da aresta e com escolha c).
  cauda N K g    : o vetor obtido aplicando as N arestas a g (da última para a primeira):
                   cauda 0 K g = g;  cauda (N+1) K g s = Σ_{s', c} K 0 s c s'·cauda N (K ∘ succ) g s'.
  opK k u s      = Σ_{s', c} k s c s'·u s'.
  norma2 m u     = Σ_s m(s)·|u(s)|².

O QUE ESTÁ PROVADO (com as hipóteses escritas em cada enunciado)
  * `expande` : Σ_{histórias (f, g)} g₀(f 0)·∏_e K e (f e) (g e) (f (e+1))·g_N(f N) = Σ_s g₀(s)·cauda N K g_N (s).
  * `cauda_succ_op` : cauda (N+1) K g = opK (K 0) (cauda N (K ∘ succ) g).
  * `cauda_norma` : se norma2 m (opK (K e) u) ≤ ρ_e²·norma2 m u para todo u, então
        norma2 m (cauda N K g) ≤ (∏_e ρ_e²)·norma2 m g.
  * `cs_pond` : |Σ_s g(s)u(s)|² ≤ (Σ_s |g(s)|²/m(s))·norma2 m u  (m > 0).
  * `schur_opK` : somas de linha Σ_{s',c}|k s c s'|·w(s') ≤ R·w(s) e de coluna
        Σ_{s,c}|k s c s'|·w(s)·m(s)/m(s') ≤ C·w(s') ⟹ norma2 m (opK k u) ≤ R·C·norma2 m u.

HIPÓTESES (não provadas aqui)
  * nenhuma além das escritas nos enunciados.

DE ONDE VÊM AS HIPÓTESES
  * não há hipóteses externas.
-/
import H13Schur
import Mathlib.Tactic

open Finset

namespace H1Lichtman

variable {σ Ch : Type*} [Fintype σ] [Fintype Ch]

/-- A aplicação de uma aresta. -/
noncomputable def opK (k : σ → Ch → σ → ℂ) (u : σ → ℂ) (s : σ) : ℂ :=
  ∑ s' : σ, ∑ c : Ch, k s c s' * u s'

/-- O vetor depois das `N` arestas (da última para a primeira). -/
noncomputable def cauda : (N : ℕ) → (Fin N → σ → Ch → σ → ℂ) → (σ → ℂ) → σ → ℂ
  | 0, _, g => g
  | N + 1, K, g => opK (K 0) (cauda N (fun e => K e.succ) g)

theorem cauda_succ_op (N : ℕ) (K : Fin (N + 1) → σ → Ch → σ → ℂ) (g : σ → ℂ) :
    cauda (N + 1) K g = opK (K 0) (cauda N (fun e => K e.succ) g) := rfl

/-- **Expansão em histórias**. -/
theorem expande : ∀ (N : ℕ) (K : Fin N → σ → Ch → σ → ℂ) (g0 gN : σ → ℂ),
    ∑ f : Fin (N + 1) → σ, ∑ g : Fin N → Ch,
      g0 (f 0) * (∏ e : Fin N, K e (f e.castSucc) (g e) (f e.succ)) * gN (f (Fin.last N))
      = ∑ s : σ, g0 s * cauda N K gN s
  | 0, K, g0, gN => by
    simp only [cauda, Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty,
      Finset.prod_empty, mul_one]
    rw [← (Equiv.funUnique (Fin 1) σ).symm.sum_comp]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    simp [Equiv.funUnique]
  | N + 1, K, g0, gN => by
    -- separa o primeiro estado e a primeira escolha
    rw [← (Fin.consEquiv (fun _ : Fin (N + 2) => σ)).sum_comp]
    simp only [Fin.consEquiv_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl (fun s0 _ => ?_)
    have ih := expande N (fun e => K e.succ)
    -- reescreve a soma interna sobre f'
    have hstep : ∀ f' : Fin (N + 1) → σ,
        ∑ g : Fin (N + 1) → Ch,
          g0 ((Fin.cons s0 f' : Fin (N + 2) → σ) 0) *
            (∏ e : Fin (N + 1), K e ((Fin.cons s0 f' : Fin (N + 2) → σ) e.castSucc) (g e)
              ((Fin.cons s0 f' : Fin (N + 2) → σ) e.succ)) *
            gN ((Fin.cons s0 f' : Fin (N + 2) → σ) (Fin.last (N + 1)))
        = g0 s0 * ∑ c : Ch, ∑ g' : Fin N → Ch, K 0 s0 c (f' 0) *
            (∏ e : Fin N, K e.succ (f' e.castSucc) (g' e) (f' e.succ)) * gN (f' (Fin.last N)) := by
      intro f'
      rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Ch)).sum_comp]
      simp only [Fin.consEquiv_apply]
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun g' _ => ?_)
      rw [Fin.prod_univ_succ]
      have e1 : (Fin.cons s0 f' : Fin (N + 2) → σ) (Fin.last (N + 1)) = f' (Fin.last N) := by
        rw [← Fin.succ_last]; rfl
      have e2 : ∀ e : Fin N,
          (Fin.cons s0 f' : Fin (N + 2) → σ) (e.succ.castSucc) = f' e.castSucc := by
        intro e; rw [← Fin.succ_castSucc]; rfl
      have e4 : ∀ e : Fin N,
          (Fin.cons s0 f' : Fin (N + 2) → σ) (e.succ.succ) = f' e.succ := by
        intro e; rfl
      have e3 : (Fin.cons s0 f' : Fin (N + 2) → σ) (Fin.succ 0) = f' 0 := rfl
      have e5 : (Fin.cons s0 f' : Fin (N + 2) → σ) (Fin.castSucc 0) = s0 := rfl
      have e6 : (Fin.cons s0 f' : Fin (N + 2) → σ) 0 = s0 := rfl
      have e7 : ∀ e : Fin N, (Fin.cons c g' : Fin (N + 1) → Ch) e.succ = g' e := fun e => rfl
      have e8 : (Fin.cons c g' : Fin (N + 1) → Ch) 0 = c := rfl
      rw [e1, e3, e5, e6, e8]
      simp only [e2, e4, e7]
      ring
    rw [Finset.sum_congr rfl (fun f' _ => hstep f'), ← Finset.mul_sum]
    congr 1
    rw [cauda_succ_op]
    unfold opK
    -- troca a ordem e usa a hipótese de indução com g0 = K 0 s0 c
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    exact ih (fun s1 => K 0 s0 c s1) gN

/-! ## Normas -/

/-- `Σ_s m(s)·|u(s)|²`. -/
noncomputable def norma2 (m : σ → ℝ) (u : σ → ℂ) : ℝ := ∑ s : σ, m s * ‖u s‖ ^ 2

theorem norma2_nonneg {m : σ → ℝ} (hm : ∀ s, 0 ≤ m s) (u : σ → ℂ) : 0 ≤ norma2 m u :=
  Finset.sum_nonneg (fun s _ => mul_nonneg (hm s) (sq_nonneg _))

/-- **Normas iteradas**. -/
theorem cauda_norma {m : σ → ℝ} (hm : ∀ s, 0 ≤ m s) :
    ∀ (N : ℕ) (K : Fin N → σ → Ch → σ → ℂ) (ρ : Fin N → ℝ),
      (∀ e u, norma2 m (opK (K e) u) ≤ ρ e ^ 2 * norma2 m u) →
      ∀ g, norma2 m (cauda N K g) ≤ (∏ e, ρ e ^ 2) * norma2 m g
  | 0, K, ρ, _, g => by simp [cauda]
  | N + 1, K, ρ, h, g => by
    rw [cauda_succ_op, Fin.prod_univ_succ]
    have ih := cauda_norma hm N (fun e => K e.succ) (fun e => ρ e.succ) (fun e u => h e.succ u) g
    calc norma2 m (opK (K 0) (cauda N (fun e => K e.succ) g))
        ≤ ρ 0 ^ 2 * norma2 m (cauda N (fun e => K e.succ) g) := h 0 _
      _ ≤ ρ 0 ^ 2 * ((∏ e : Fin N, ρ e.succ ^ 2) * norma2 m g) :=
          mul_le_mul_of_nonneg_left ih (sq_nonneg _)
      _ = ρ 0 ^ 2 * (∏ e : Fin N, ρ e.succ ^ 2) * norma2 m g := by ring

/-- **Cauchy–Schwarz ponderado**. -/
theorem cs_pond {m : σ → ℝ} (hm : ∀ s, 0 < m s) (g u : σ → ℂ) :
    ‖∑ s : σ, g s * u s‖ ^ 2 ≤ (∑ s : σ, ‖g s‖ ^ 2 / m s) * norma2 m u := by
  have h1 : ‖∑ s : σ, g s * u s‖ ≤ ∑ s : σ, (‖g s‖ / Real.sqrt (m s)) * (Real.sqrt (m s) * ‖u s‖) := by
    refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl (fun s _ => ?_)))
    rw [norm_mul]
    have := Real.sqrt_pos.mpr (hm s)
    field_simp
  have h3 : ∀ s, (‖g s‖ / Real.sqrt (m s)) ^ 2 = ‖g s‖ ^ 2 / m s := by
    intro s; rw [div_pow, Real.sq_sqrt (hm s).le]
  have h4 : ∀ s, (Real.sqrt (m s) * ‖u s‖) ^ 2 = m s * ‖u s‖ ^ 2 := by
    intro s; rw [mul_pow, Real.sq_sqrt (hm s).le]
  have hA : 0 ≤ ∑ s : σ, (‖g s‖ / Real.sqrt (m s)) * (Real.sqrt (m s) * ‖u s‖) :=
    Finset.sum_nonneg (fun s _ => mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
  calc ‖∑ s : σ, g s * u s‖ ^ 2
      ≤ (∑ s : σ, (‖g s‖ / Real.sqrt (m s)) * (Real.sqrt (m s) * ‖u s‖)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ ≤ (∑ s : σ, (‖g s‖ / Real.sqrt (m s)) ^ 2) * (∑ s : σ, (Real.sqrt (m s) * ‖u s‖) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = (∑ s : σ, ‖g s‖ ^ 2 / m s) * norma2 m u := by
        simp only [h3, h4]; rfl

/-- **Teste de Schur** para uma aresta com escolhas, na norma `L²(m)`. -/
theorem schur_opK {m : σ → ℝ} (hm : ∀ s, 0 < m s) {w : σ → ℝ} (hw : ∀ s, 0 < w s)
    (k : σ → Ch → σ → ℂ) {R C : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ s, ∑ s' : σ, ∑ c : Ch, ‖k s c s'‖ * w s' ≤ R * w s)
    (hC : ∀ s', ∑ s : σ, ∑ c : Ch, ‖k s c s'‖ * w s * m s / m s' ≤ C * w s')
    (u : σ → ℂ) : norma2 m (opK k u) ≤ R * C * norma2 m u := by
  set a : σ → σ → ℂ := fun s s' => (∑ c : Ch, k s c s') / (m s' : ℂ) with ha
  have hop : ∀ s, opK k u s = ∑ s' : σ, a s s' * u s' * (m s' : ℂ) := by
    intro s
    unfold opK
    refine Finset.sum_congr rfl (fun s' _ => ?_)
    rw [ha]
    have : (m s' : ℂ) ≠ 0 := by exact_mod_cast (hm s').ne'
    rw [← Finset.sum_mul]
    field_simp
  have hnorm_a : ∀ s s', ‖a s s'‖ ≤ (∑ c : Ch, ‖k s c s'‖) / m s' := by
    intro s s'
    rw [ha, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hm s')]
    exact div_le_div_of_nonneg_right (norm_sum_le _ _) (hm s').le
  have hR' : ∀ s ∈ (Finset.univ : Finset σ),
      ∑ s' ∈ (Finset.univ : Finset σ), ‖a s s'‖ * w s' * m s' ≤ R * w s := by
    intro s _
    calc ∑ s' ∈ (Finset.univ : Finset σ), ‖a s s'‖ * w s' * m s'
        ≤ ∑ s' : σ, (∑ c : Ch, ‖k s c s'‖) / m s' * w s' * m s' := by
          refine Finset.sum_le_sum (fun s' _ => ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnorm_a s s') (hw s').le)
            (hm s').le
      _ = ∑ s' : σ, ∑ c : Ch, ‖k s c s'‖ * w s' := by
          refine Finset.sum_congr rfl (fun s' _ => ?_)
          have := (hm s').ne'
          rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          field_simp
      _ ≤ R * w s := hR s
  have hC' : ∀ s' ∈ (Finset.univ : Finset σ),
      ∑ s ∈ (Finset.univ : Finset σ), ‖a s s'‖ * w s * m s ≤ C * w s' := by
    intro s' _
    calc ∑ s ∈ (Finset.univ : Finset σ), ‖a s s'‖ * w s * m s
        ≤ ∑ s : σ, (∑ c : Ch, ‖k s c s'‖) / m s' * w s * m s := by
          refine Finset.sum_le_sum (fun s _ => ?_)
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnorm_a s s') (hw s).le)
            (hm s).le
      _ = ∑ s : σ, ∑ c : Ch, ‖k s c s'‖ * w s * m s / m s' := by
          refine Finset.sum_congr rfl (fun s _ => ?_)
          rw [Finset.sum_div, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun c _ => ?_)
          ring
      _ ≤ C * w s' := hC s'
  have hS := schur_ponderado (Finset.univ : Finset σ) (Finset.univ : Finset σ) a m m w w
    (fun s _ => (hm s).le) (fun s _ => (hm s).le) (fun s _ => hw s) (fun s _ => hw s) hR0 hR' hC' u
  unfold norma2
  calc ∑ s : σ, m s * ‖opK k u s‖ ^ 2
      = ∑ s ∈ (Finset.univ : Finset σ), m s * ‖∑ s' ∈ (Finset.univ : Finset σ),
          a s s' * u s' * (m s' : ℂ)‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun s _ => ?_)
        rw [hop s]
    _ ≤ R * C * ∑ s' ∈ (Finset.univ : Finset σ), m s' * ‖u s'‖ ^ 2 := hS

end H1Lichtman

#print axioms H1Lichtman.expande
#print axioms H1Lichtman.cauda_norma
#print axioms H1Lichtman.cs_pond
#print axioms H1Lichtman.schur_opK
