module

public import Brunnian.AppendixTube.Radius

/-!
# The compact exterior is a strong deformation retract

In each full tube chart the deformation is the radial formula, and
on the complement of the closed unit tubes it is the identity. These
open sets cover the ambient sphere. Continuity of the homotopy is
asserted on the link complement, where every normal coordinate is nonzero.
-/

@[expose] public section
noncomputable section
namespace Brunnian.AppendixTube.Tubes
open Set Function Topology Appendix unitInterval ContinuousMap

variable {n m : ℕ} {L : Link n m} (T : Tubes L)

open scoped Classical in
def step (r : I × S (n+2)) : S (n+2) :=
  if h : ∃ i, r.2 ∈ range (T.map i) then
    let p := h.choose_spec.choose
    T.map h.choose (p.1,push r.1 p.2)
  else r.2

theorem on_chart (i : Fin m) (p : S n × ℂ) (t : I) :
    T.step (t,T.map i p) = T.map i (p.1,push t p.2) := by
  have h : ∃ j, T.map i p ∈ range (T.map j) := ⟨i,mem_range_self p⟩
  rw [step,dite_eq_left h]
  dsimp only
  obtain ⟨a,b⟩ := T.joint h.choose_spec.choose_spec
  exact congrArg₂ (fun j (q : S n × ℂ) => T.map j (q.1,push t q.2)) a b

theorem off_charts {y : S (n+2)} (a : ¬ ∃ i, y ∈ range (T.map i)) (t : I) :
    T.step (t,y) = y := by rw [step,dite_eq_right a]

theorem fixed {y : S (n+2)} (a : y ∈ T.exterior) (t : I) : T.step (t,y) = y := by
  by_cases h : ∃ i, y ∈ range (T.map i)
  · obtain ⟨i,p,rfl⟩ := h
    rw [T.on_chart,push_fixed ((T.in_exterior i p).mp a)]
  exact T.off_charts h t

theorem first (y : S (n+2)) : T.step (0,y) = y := by
  by_cases h : ∃ i, y ∈ range (T.map i)
  · obtain ⟨i,p,rfl⟩ := h
    rw [T.on_chart,push_zero]
  exact T.off_charts h 0

theorem avoids {y : S (n+2)} (a : y ∈ L.supportᶜ) (t : I) :
    T.step (t,y) ∈ L.supportᶜ := by
  by_cases h : ∃ i, y ∈ range (T.map i)
  · obtain ⟨i,p,rfl⟩ := h
    rw [T.on_chart,mem_compl_iff,T.support]
    exact push_ne (fun e => a ((T.support i p).mpr e)) _
  rw [T.off_charts h]
  exact a

theorem last {y : S (n+2)} (a : y ∈ L.supportᶜ) :
    T.step (1,y) ∈ T.exterior := by
  by_cases h : ∃ i, y ∈ range (T.map i)
  · obtain ⟨i,p,rfl⟩ := h
    rw [T.on_chart,T.in_exterior]
    exact push_one (fun e => a ((T.support i p).mpr e))
  rw [T.off_charts h]
  intro k
  obtain ⟨i,p,_,e⟩ := mem_iUnion.mp k
  exact h ⟨i,p,e⟩

theorem off_solids : (⋃ i, T.solid i)ᶜ ⊆ T.exterior := by
  apply compl_subset_compl.mpr
  exact iUnion_mono fun _ => image_mono (prod_mono Subset.rfl Metric.ball_subset_closedBall)

theorem continuous_step {r : I × S (n+2)} (a : r.2 ∈ L.supportᶜ) : ContinuousAt T.step r := by
  rcases r with ⟨t,y⟩
  by_cases h : ∃ i, y ∈ range (T.map i)
  · obtain ⟨i,p,rfl⟩ := h
    have n : p.2 ≠ 0 := fun e => a ((T.support i p).mpr e)
    have op := (IsOpenEmbedding.id (X := I)).prodMap (T.op i)
    apply (op.continuousAt_iff (g := T.step) (x := (t,p))).mp
    have e : T.step ∘ Prod.map (@id I) (T.map i) =
        fun q => T.map i (q.2.1,push q.1 q.2.2) := funext fun _ => T.on_chart i _ _
    rw [e]
    exact (T.op i).continuous.continuousAt.comp
      (continuous_snd.fst.continuousAt.prodMk_nhds
        (push_continuousAt continuous_fst.continuousAt continuous_snd.snd.continuousAt n))
  have k : y ∈ (⋃ i, T.solid i)ᶜ := by
    intro b
    obtain ⟨i,p,_,e⟩ := mem_iUnion.mp b
    exact h ⟨i,p,e⟩
  have o := (isClosed_iUnion_of_finite fun i => (T.compact_solid i).isClosed).isOpen_compl
  apply continuous_snd.continuousAt.congr
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (o.mem_nhds k)]
    with p hp using (T.fixed (T.off_solids hp) p.1).symm

def deform : C(I × L.Complement,L.Complement) := by
  let f : I × L.Complement → I × S (n+2) := fun z => (z.1,z.2.val)
  have c : Continuous f := continuous_fst.prodMk continuous_snd.subtype_val
  have u : Continuous (T.step ∘ f) := continuous_iff_continuousAt.mpr fun z =>
    (T.continuous_step (r := f z) z.2.property).comp c.continuousAt
  exact ⟨fun z => ⟨_,T.avoids z.2.property z.1⟩,u.subtype_mk _⟩

def retract : C(L.Complement,T.X) :=
  ⟨fun x => ⟨_,T.last x.property⟩,
    (T.deform.continuous.subtype_val.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩

theorem fixed_deform (t : I) (x : T.X) : T.deform (t,T.incl x) = T.incl x :=
  Subtype.ext (T.fixed x.property t)

@[simp] theorem retract_incl (x : T.X) : T.retract (T.incl x) = x :=
  Subtype.ext (T.fixed x.property 1)

def equiv : T.X ≃ₕ L.Complement where
  toFun := T.incl
  invFun := T.retract
  left_inv := by rw [show T.retract.comp T.incl = ContinuousMap.id _ from ext T.retract_incl]
  right_inv := Homotopic.symm ⟨⟨T.deform,fun x => Subtype.ext (T.first x.val),fun _ => rfl⟩⟩

def π (b : T.X) : FundamentalGroup T.X b ≃* FundamentalGroup L.Complement (T.incl b) :=
  (FundamentalGroupoidFunctor.equivOfHomotopyEquiv T.equiv).fullyFaithfulFunctor.mulEquivEnd
    (FundamentalGroupoid.mk b)

theorem π_loop {b : T.X} (p : Path b b) :
    T.π b (loopClass p) = loopClass (p.map T.incl.continuous) := rfl

end Brunnian.AppendixTube.Tubes
