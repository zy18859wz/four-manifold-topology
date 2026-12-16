module

public import Brunnian.EdgeCover.Charts

/-!
# Right translations of the discrete covering

The transition functions act on the left, so right multiplication
preserves all chart identifications and commutes with path transport.
-/

@[expose] public section
noncomputable section
namespace Brunnian.EdgeCover.Charts
open Set Function Topology Filter
open scoped unitInterval

variable {X G : Type} [TopologicalSpace X] [Group G] [TopologicalSpace G]
    [DiscreteTopology G] (D : Charts X G) {x y : X}

def deck (g : G) (z : D.Total) : D.Total := D.point z.proj (D.index z * g)

theorem deck_continuous (g : G) : Continuous (D.deck g) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  let i := D.active z.proj
  let c := D.bundle.localTriv i
  have e : D.bundle.proj z ∈ c.baseSet := D.active_mem z.proj
  have h : ContinuousAt c z := c.toOpenPartialHomeomorph.continuousAt (c.mem_source.mpr e)
  have mul : Continuous (fun r : G => r * g) := continuous_of_discreteTopology
  refine c.continuousAt_of_comp_left D.bundle.continuous_proj.continuousAt e ?_
  have f : ContinuousAt (fun w => ((c w).1,(c w).2 * g)) z :=
    h.fst.prodMk (mul.continuousAt.comp h.snd)
  exact f.congr (Eventually.of_forall fun w => by
    simp only [comp_apply,c,chart]
    change (w.proj,D.frame i w.proj * D.index w * g) =
      (w.proj,D.frame i w.proj * (D.index w * g))
    rw [mul_assoc])

def sheet (x : X) (g : G) : ↥(D.bundle.proj ⁻¹' {x}) := ⟨D.point x g,rfl⟩

@[simp] theorem index_sheet (x : X) (g : G) : D.index (D.sheet x g).val = g := rfl

@[simp] theorem sheet_index (e : ↥(D.bundle.proj ⁻¹' {x})) :
    D.sheet x (D.index e.val) = e := by
  rcases e with ⟨⟨z,q⟩,hz⟩
  change z = x at hz
  subst x
  rfl

def travel (p : Path.Homotopic.Quotient x y) (g : G) : G :=
  D.index (D.covers.monodromy p (D.sheet x g)).val

theorem travel_mul (p : Path.Homotopic.Quotient x y) (a g : G) :
    D.travel p (a*g) = D.travel p a * g := by
  obtain ⟨γ,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  let lift₀ := D.covers.liftPath γ (D.point x a) γ.source
  let lift₁ : C(I,D.Total) := ⟨D.deck g ∘ lift₀,(D.deck_continuous g).comp lift₀.continuous⟩
  have u : D.bundle.proj ∘ lift₁ = γ := D.covers.liftPath_lifts γ (D.point x a) γ.source
  have k : lift₁ 0 = (D.sheet x (a*g)).val := by
    change D.deck g (lift₀ 0) = D.deck g (D.point x a)
    rw [show lift₀ 0 = D.point x a from D.covers.liftPath_zero ..]
  have he := D.covers.monodromy_eq_apply_one (γ := γ) (e := D.sheet x (a*g)) u k
  rw [travel,travel,he,IsCoveringMap.coe_monodromy_mk]
  rfl

theorem travel_trans {z : X} (p : Path.Homotopic.Quotient x y)
    (q : Path.Homotopic.Quotient y z) (g : G) :
    D.travel (p.trans q) g = D.travel q (D.travel p g) := by
  rw [travel,IsCoveringMap.monodromy_trans_apply,travel,travel,sheet_index]

theorem travel_refl (x : X) (g : G) : D.travel (.refl x) g = g := by
  rw [travel,IsCoveringMap.monodromy_refl]
  rfl

def read (x : X) : FundamentalGroup X x →* G where
  toFun a := D.travel a.asHom 1
  map_one' := D.travel_refl x 1
  map_mul' a b := by
    change D.travel (b.asHom.trans a.asHom) 1 = _
    rw [travel_trans,← travel_mul,one_mul]

end Brunnian.EdgeCover.Charts
