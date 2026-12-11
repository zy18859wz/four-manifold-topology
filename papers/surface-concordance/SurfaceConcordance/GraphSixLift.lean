import SurfaceConcordance.GraphSixDisk

/-! Lift the actual extended band. The straight reparametrization of the
radius is equivariant, so the deck exchange and the rim can be tracked
through the homotopy without any covering classification input. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann Mobius rim reflect)
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

def enlarge (r t : I) : I := Set.Icc.convexComb (middle r) r t

theorem enlarge_flip (r t : I) : enlarge (reflect.d r) t = reflect.d (enlarge r t) := by
  apply Subtype.ext
  change (1-(t:ℝ))*(1/4+(1-(r:ℝ))/2)+(t:ℝ)*(1-(r:ℝ)) =
    1-((1-(t:ℝ))*(1/4+(r:ℝ)/2)+(t:ℝ)*(r:ℝ))
  ring

theorem enlarge_edge (t : I) : enlarge 0 t = flank t := by
  apply Subtype.ext
  change (1-(t:ℝ))*(1/4+0/2)+(t:ℝ)*0 = (1-(t:ℝ))/4
  ring

def enlargeBand (b : C(Mobius,N)) : C(I × Ann,N) :=
  ⟨fun z => b (reflect.q (enlarge z.2.1 z.1,z.2.2)),
    b.continuous.comp (reflect.continuous_q.comp
      ((show Continuous (fun z : I × Ann => enlarge z.2.1 z.1) by
        unfold enlarge Set.Icc.convexComb
        fun_prop).prodMk continuous_snd.snd))⟩

theorem extended_annulus (n : ℤ) {a : C(Ann,Q)}
    (init : ∀ u, a (0,u) = topAnn (Concat.mid,u))
    (b : C(Mobius,N)) (emb : IsClosedEmbedding b)
    (old : ∀ x, b (shrink x) = includedBand n x)
    (added : ∀ z, b (outer z) = includeQ (a z)) :
    ∃ j : C(Ann,LiftN), IsClosedEmbedding j ∧
      (∀ z, projection (j z) = b (reflect.q z)) ∧
      (∀ z, j (reflect.turn z) = invol (j z)) ∧
      projection ⁻¹' range b = range j ∧
      (∀ u, j (0,u) = sectionQ (a (1,u))) ∧
      (∀ u, j (Concat.mid,u) = annulusAbove n (Concat.mid,u)) := by
  let P := enlargeBand b
  have zero (z : Ann) : P (0,z) = projection (annulusAbove n z) := by
    change b (reflect.q (enlarge z.1 0,z.2)) = _
    rw [enlarge,Set.Icc.convexComb_zero,annulus_descends]
    exact old (reflect.q z)
  let L := cover.liftHomotopy P (annulusAbove n) zero
  have down (t : I) (z : Ann) : projection (L (t,z)) = b (reflect.q (enlarge z.1 t,z.2)) :=
    congrFun (cover.liftHomotopy_lifts P (annulusAbove n) zero) (t,z)
  have first (z : Ann) : L (0,z) = annulusAbove n z :=
    cover.liftHomotopy_zero P (annulusAbove n) zero z
  let j : C(Ann,LiftN) := ⟨fun z => L (1,z), L.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have over (z : Ann) : projection (j z) = b (reflect.q z) := by
    change projection (L (1,z)) = _
    rw [down,enlarge,Set.Icc.convexComb_one]
  have turn (z : Ann) : j (reflect.turn z) = invol (j z) := by
    have start : L (0,reflect.turn z) = invol (L (0,z)) := by
      rw [first,first,annulus_turn]
    apply congrFun (cover.eq_of_comp_eq
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (invol.continuous.comp (L.continuous.comp (continuous_id.prodMk continuous_const)))
      _ (0:I) start) (1:I)
    funext t
    change projection (L (t,reflect.turn z)) = projection (L (t,z))
    rw [down,down]
    change b (reflect.q (enlarge (reflect.d z.1) t,z.2+Band.half)) = _
    rw [enlarge_flip]
    exact congrArg b (reflect.q_turn (enlarge z.1 t,z.2))
  refine ⟨j,j.continuous.isClosedEmbedding ?_,over,turn,?_,?_,?_⟩
  · intro x y h
    have eq := emb.injective ((over x).symm.trans ((congrArg projection h).trans (over y)))
    rcases (reflect.eq x y).mp eq with e|e
    · exact e.symm
    · subst y
      exact (invol_free _ ((turn x).symm.trans h.symm)).elim
  · ext y
    constructor
    · rintro ⟨x,h⟩
      obtain ⟨z,rfl⟩ := reflect.surj x
      rcases (fibers (j z) y).mp ((over z).trans h) with e|e
      · exact ⟨_,e.symm⟩
      · exact ⟨_,(turn z).trans e.symm⟩
    · rintro ⟨x,rfl⟩
      exact ⟨_,(over x).symm⟩
  · intro u
    have start : L (0,(0,u)) = sectionQ (a (0,u)) := by
      rw [first,annulus_boundary,init]
    apply congrFun (cover.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      (sectionQ.continuous.comp (a.continuous.comp (continuous_id.prodMk continuous_const)))
      _ (0:I) start) (1:I)
    funext t
    change projection (L (t,(0,u))) = includeQ (a (t,u))
    rw [down]
    change b (reflect.q (enlarge 0 t,u)) = _
    rw [enlarge_edge]
    exact added (t,u)
  · intro u
    apply congrFun (cover.eq_of_comp_eq (L.continuous.comp (continuous_id.prodMk continuous_const))
      continuous_const _ (0:I) (first (Concat.mid,u))) (1:I)
    funext t
    change projection (L (t,(Concat.mid,u))) = projection (annulusAbove n (Concat.mid,u))
    have e : middle Concat.mid = Concat.mid := by
      apply Subtype.ext
      change (1/4:ℝ)+(1/2)/2=1/2
      norm_num
    rw [down,enlarge,annulus_descends]
    change b (reflect.q (Set.Icc.convexComb (middle Concat.mid) Concat.mid t,u)) = _
    rw [e,Set.Icc.convexComb_eq,← old]
    change _ = b (reflect.q (middle Concat.mid,u))
    rw [e]

theorem straight_lift {d : ℕ} (hd : 0 < d) (u : Cycle) :
    sectionQ (straight hd (1,u)) = liftSheets d (sheetCircle d u) := by
  rw [show liftSheets d (sheetCircle d u) =
    sectionQ (annular (Concat.mid,u),clip (2*level d (d-1))) from lifted_last_annular d _]
  exact congrArg sectionQ (Prod.ext rfl (heightTo_end (times d (last hd))))

theorem elbow_lift (u : Cycle) :
    sectionQ (elbow (1,u)) = torusLift (torusCircle u) := by
  have e : elbow (1,u) = (c₀ u,Concat.mid) :=
    embed_Q.injective ((elbow_end u).trans (torus_left u Concat.mid))
  exact (congrArg sectionQ e).trans (lift_on_left u Concat.mid).symm

theorem compatible_rim {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}
    {b : C(Mobius,N)} (meet : b ⁻¹' range f = range rim)
    {l : C(S,LiftN)} (pr : ∀ x, projection (l x) = f x) (fi : Function.Injective f)
    {j : C(Ann,LiftN)} (over : ∀ z, projection (j z) = b (reflect.q z))
    (turn : ∀ z, j (reflect.turn z) = invol (j z))
    (edge : ∀ u, j (0,u) = l (c u)) :
    j ⁻¹' range l = ({0} : Set I) ×ˢ univ := by
  ext z
  constructor
  · rintro ⟨x,h⟩
    have e : reflect.q z ∈ b ⁻¹' range f :=
      ⟨x,(pr x).symm.trans ((congrArg projection h).trans (over z))⟩
    rw [meet] at e
    obtain ⟨u,hu⟩ := e
    rcases (reflect.eq (0,u) z).mp hu with hz|hz
    · exact ⟨congrArg Prod.fst hz,mem_univ _⟩
    · subst z
      rw [turn,edge] at h
      have q : x = c u := fi ((pr _).symm.trans ((congrArg projection h).trans (pr _)))
      subst x
      exact (invol_free _ h.symm).elim
  · rintro ⟨h,_⟩
    exact ⟨c z.2,(edge _).symm.trans (congrArg j
      (show (0,z.2) = z from Prod.ext (show z.1 = 0 from h).symm rfl))⟩

end SurfaceConcordance.GraphBuild.Cyclic

