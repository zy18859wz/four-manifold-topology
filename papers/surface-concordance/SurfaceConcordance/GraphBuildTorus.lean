import SurfaceConcordance.GraphBuildSheets
import SurfaceConcordance.KleinBundle

/-! The genus-one surface in the same double. A pair of circle-valued
maps on the entire double detects its two generators, with degree two in
the longitudinal direction and degree one in the vertical direction. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Topology Set
open Klein (Ann)
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

abbrev Tor := Cycle × Cycle

def c₀ : C(Cycle,Surface) :=
  ⟨fun x => B (Concat.mid,x),B.continuous.comp (continuous_const.prodMk continuous_id)⟩

def sweep : C(ℝ,C(Cycle,N)) :=
  (⟨fun z : ℝ × Cycle => climb (Concat.mid,z.2) z.1,
    climb_cont.comp ((continuous_const.prodMk continuous_snd).prodMk continuous_fst)⟩ :
    C(ℝ × Cycle,N)).curry

theorem sweep_closed : sweep 0 = sweep 1 := by
  apply ContinuousMap.ext
  intro x
  change climb (Concat.mid,x) 0 = climb (Concat.mid,x) 1
  norm_num [climb,clip,projIcc]
  exact agree_low _

def sweepCircle : C(Cycle,C(Cycle,N)) :=
  ⟨_,AddCircle.liftIco_zero_continuous sweep_closed sweep.continuous.continuousOn⟩

def torusMap : C(Tor,N) :=
  ⟨fun z => sweepCircle z.2 z.1, sweepCircle.uncurry.continuous.comp continuous_swap⟩

def rep (y : Cycle) : ℝ := (AddCircle.equivIco (1:ℝ) 0 y).val
theorem rep_range (y : Cycle) : rep y ∈ Ico (0:ℝ) 1 := by
  simpa [rep] using (AddCircle.equivIco (1:ℝ) 0 y).property

theorem torus_eq (z : Tor) : torusMap z = climb (Concat.mid,z.1) (rep z.2) := rfl

theorem vertical_read (z : Tor) : vertical (torusMap z) = z.2 := by
  rw [torus_eq,read_climb _ (by constructor <;> linarith [(rep_range z.2).1,(rep_range z.2).2])]
  exact AddCircle.coe_equivIco

theorem torus_fold (z : Tor) : ∃ t, fold (torusMap z) = attach.L (c₀ z.1,t) :=
  fold_climb (Concat.mid,z.1) (rep z.2)

theorem c_inj : Function.Injective c₀ := fun _ _ h =>
  congrArg (fun p : Ann => p.2) (B_closed.injective h)

theorem torus_closed : IsClosedEmbedding torusMap := by
  apply torusMap.continuous.isClosedEmbedding
  intro z w h
  obtain ⟨t,ht⟩ := torus_fold z
  obtain ⟨s,hs⟩ := torus_fold w
  have e := attach.inj_left (ht.symm.trans ((congrArg fold h).trans hs))
  exact Prod.ext (c_inj (congrArg (fun p : Q => p.1) e))
    ((vertical_read z).symm.trans ((congrArg vertical h).trans (vertical_read w)))

def longitudinalV : C(Klein.V,Cycle) :=
  Klein.joint.descend ⟨fun z => z.2+z.2,continuous_snd.add continuous_snd⟩ (by
    intro z
    change (z.2+Band.half)+(z.2+Band.half) = z.2+z.2
    rw [add_add_add_comm,Band.half_add_half,add_zero])

def readTorus : C(N,Tor) :=
  ⟨fun y => (longitudinalV (retractV y),vertical y),
    (longitudinalV.continuous.comp retractV.continuous).prodMk vertical.continuous⟩

def doubleAngle : C(Tor,Tor) :=
  ⟨fun z => (z.1+z.1,z.2),(continuous_fst.add continuous_fst).prodMk continuous_snd⟩

theorem reads_twice : readTorus.comp torusMap = doubleAngle := by
  apply ContinuousMap.ext
  intro z
  refine Prod.ext ?_ (vertical_read z)
  obtain ⟨r,hr⟩ := torus_fold z
  change longitudinalV (toV (fold (torusMap z))) = z.1+z.1
  rw [hr]
  rfl

def halfTurn (z : Tor) : Tor := (z.1+Band.half,z.2)

theorem double_surj : Function.Surjective doubleAngle := by
  rintro ⟨x,y⟩
  refine ⟨(ang (rep x/2),y),Prod.ext ?_ rfl⟩
  change ((rep x/2:ℝ):Cycle) + ((rep x/2:ℝ):Cycle) = x
  rw [← AddCircle.coe_add,show rep x/2 + rep x/2 = rep x by ring]
  exact AddCircle.coe_equivIco

theorem double_cover : IsCoveringMap doubleAngle := by
  apply Band.covering_of_involution halfTurn _ _ (by unfold halfTurn; fun_prop) _
    (.of_surjective_continuous double_surj doubleAngle.continuous)
  · intro x y
    constructor
    · intro h
      have sy := congrArg (fun z : Tor => z.2) h
      change x.2 = y.2 at sy
      have e : x.1+x.1 = y.1+y.1 := congrArg (fun z : Tor => z.1) h
      have k : y.1-x.1 = -(y.1-x.1) := by
        apply eq_neg_iff_add_eq_zero.mpr
        rw [sub_add_sub_comm,e,sub_self]
      rcases (Klein.neg_fixed _).mp k with a|a
      · exact .inl (Prod.ext (sub_eq_zero.mp a) sy.symm)
      · exact .inr (Prod.ext ((sub_eq_iff_eq_add.mp a).trans (add_comm _ _)) sy.symm)
    · rintro (rfl|rfl)
      · rfl
      · change (x.1+x.1,x.2) = ((x.1+Band.half)+(x.1+Band.half),x.2)
        rw [add_add_add_comm,Band.half_add_half,add_zero]
  · intro z
    simp [halfTurn,add_assoc,Band.half_add_half]
  · intro z e
    have h : z.1+Band.half = z.1 := congrArg (fun z : Tor => z.1) e
    exact Band.half_ne_zero (add_left_cancel (h.trans (add_zero _).symm))

theorem torus_pi_injective (z : Tor) : Function.Injective (FundamentalGroup.map torusMap z) := by
  have inj : Function.Injective (FundamentalGroup.map (readTorus.comp torusMap) z) := by
    rw [reads_twice]
    intro a b e
    apply CategoryTheory.End.ext
    exact double_cover.injective_path_homotopic_map z z (congrArg (fun u => u.asHom) e)
  intro a b e
  apply inj
  have formula (p : FundamentalGroup Tor z) :
      FundamentalGroup.map (readTorus.comp torusMap) z p =
        FundamentalGroup.map readTorus (torusMap z) (FundamentalGroup.map torusMap z p) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  rw [formula,formula,e]

end SurfaceConcordance.GraphBuild.Cyclic

