import EmbeddedSurfaces.Geometry.SeedParityPresentation

/-! The van Kampen connecting path with its actual upper and lower page accesses
and the straight interval fiber between them. -/
noncomputable section
open Set Topology OAI.AlgebraicTopology.VanKampen
open scoped OAI.AlgebraicTopology.VanKampen
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 1200000
namespace EmbeddedSurfaces.Geometry.Seed.PageCover
open PageBoundary ProductMarking Horizontal
attribute [local irreducible] ProductMarking.actual
variable {g : ℕ} {κ : Type*} (D : Regions g κ) (j : κ)
local notation "P" => cover D
local notation "E" => ((surfaceEquiv g).symm : C(wall g,surface g))
local notation "z₀" => (D.point j).val
private def fiber : C(unitInterval,surface g) :=
  (E).comp ⟨fun s => ⟨(z₀,s),Or.inr (D.point j).property.1⟩,
    (continuous_const.prodMk continuous_id).subtype_mk _⟩

/-- The actual downward fiber at a based overlap point. -/
def straightFiber : Path (Horizontal.upper g z₀) (Horizontal.lower g z₀) :=
  ((⟨ContinuousMap.id _,rfl,rfl⟩ : Path (0:unitInterval) 1).symm).map (fiber D j).continuous

/-- The page-access route belonging to the chosen van Kampen edge. -/
def rootedRoute : Path (Horizontal.upper g (south g)) (Horizontal.lower g (south g)) :=
  ((rootPath D j).map (Horizontal.upper g).continuous).trans
    ((straightFiber D j).trans ((rootPath D j).map (Horizontal.lower g).continuous).symm)

private def wallIncl (b : Bool) : C(band g b,surface g) := (E).comp (into (band g b))
private theorem vertical_part :
    let u := (P).leftInclusion () j ((P).overlapBasepoint () j)
    let v := (P).rightInclusion () j ((P).overlapBasepoint () j)
    ((.mk ((contraction g true).evalAt u) : Arrow _ _).map (wallIncl true)) ▷
      ((.mk ((contraction g false).evalAt v) : Arrow _ _).map (wallIncl false)).symm =
        .mk (straightFiber D j) := by
  dsimp only
  let u := (P).leftInclusion () j ((P).overlapBasepoint () j)
  let v := (P).rightInclusion () j ((P).overlapBasepoint () j)
  let a := (contraction g true).evalAt u
  let b := (contraction g false).evalAt v
  let k₁ := a.map (by fun_prop : Continuous fun x : band g true => x.val.val.2)
  let k₂ := b.map (by fun_prop : Continuous fun x : band g false => x.val.val.2)
  have h₁ : a.map (wallIncl true).continuous = k₁.map (fiber D j).continuous := by apply Path.ext; funext t; rfl
  have h₂ : b.map (wallIncl false).continuous = k₂.map (fiber D j).continuous := by apply Path.ext; funext t; rfl
  change Path.Homotopic.Quotient.mk (a.map (wallIncl true).continuous) ▷ (Path.Homotopic.Quotient.mk (b.map (wallIncl false).continuous)).symm = _
  rw [h₁,h₂,Path.Homotopic.Quotient.mk_map,Path.Homotopic.Quotient.mk_map,←map_rev,←map_trans]
  change _ = (Path.Homotopic.Quotient.mk ((⟨ContinuousMap.id _,rfl,rfl⟩ : Path (0:unitInterval) 1).symm)).map (fiber D j)
  exact congrArg (fun w : Arrow (1:unitInterval) 0 => w.map (fiber D j)) (Subsingleton.elim ..)

/-- The two half-intervals in the edge connector compose to the straight
downward fiber, with exactly the edge's specified access on each page. -/
theorem rootedRoute_class : ((P).connectingPath () j).map E = .mk (rootedRoute D j) := by
  let u := (P).leftInclusion () j ((P).overlapBasepoint () j)
  let v := (P).rightInclusion () j ((P).overlapBasepoint () j)
  let a := (rootPath D j).map (side g true).continuous
  let b := (rootPath D j).map (side g false).continuous
  let A : Arrow _ _ := .mk ((contraction g true).evalAt u)
  let B : Arrow _ _ := .mk ((contraction g false).evalAt v)
  let U := ((Path.Homotopic.Quotient.mk a ▷ A).map (into (band g true)))
  let V := ((Path.Homotopic.Quotient.mk b ▷ B).map (into (band g false)))
  change (U ▷ V.symm).map E = _
  rw [map_trans,map_rev]
  change ((Path.Homotopic.Quotient.mk a ▷ A).map (wallIncl true)) ▷ (((Path.Homotopic.Quotient.mk b ▷ B).map (wallIncl false)).symm) = _
  rw [map_trans,map_trans,rev_trans]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [←Path.Homotopic.Quotient.trans_assoc (A.map (wallIncl true)),vertical_part D j]
  simp only [rootedRoute,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm]
  rfl

/-- The overlap supplies a homotopy from its projection to the upper page
to its projection to the lower page by descending at its actual perimeter point. -/
def edgeDescent :
    ((Horizontal.upper g).comp (⟨fun x : (P).E () j => x.val.val.1,by fun_prop⟩ : C(_,Page g))).Homotopy
      ((Horizontal.lower g).comp (⟨fun x : (P).E () j => x.val.val.1,by fun_prop⟩ : C(_,Page g))) := by
  let π : C((P).E () j,Page g) := ⟨fun x => x.val.val.1,by fun_prop⟩
  have per (x : (P).E () j) : π x ∈ perimeter g := by
    rcases x.val.property with h|h
    · have ht : x.val.val.2.val ∈ Ioo (1/3:ℝ) (2/3) := x.property.2
      rcases h with h|h <;> rw [h] at ht <;> norm_num at ht
    · exact h
  let lift : C(unitInterval × (P).E () j,wall g) :=
    ⟨fun u => ⟨(π u.2,unitInterval.symm u.1),Or.inr (per u.2)⟩,
      ((π.continuous.comp continuous_snd).prodMk (unitInterval.continuous_symm.comp continuous_fst)).subtype_mk _⟩
  exact { toContinuousMap := (E).comp lift
          map_zero_left := fun x => by dsimp [lift]; simp; rfl
          map_one_left := fun x => by dsimp [lift]; simp; rfl }

/-- The same actual connector may be based at any other point of its overlap.
Continue the *same* access along the edge on both horizontal pages. -/
theorem connector_at {y : (P).E () j} (b : Path ((P).overlapBasepoint () j) y) :
    let π : C((P).E () j,Page g) := ⟨fun x => x.val.val.1,by fun_prop⟩
    let access := (rootPath D j).trans (b.map π.continuous)
    ((P).connectingPath () j).map E =
      (Path.Homotopic.Quotient.mk (access.map (Horizontal.upper g).continuous)) ▷
      (.mk ((edgeDescent D j).evalAt y)) ▷ (Path.Homotopic.Quotient.mk (access.map (Horizontal.lower g).continuous)).symm := by
  let π : C((P).E () j,Page g) := ⟨fun x => x.val.val.1,by fun_prop⟩
  let U := (Horizontal.upper g).comp π
  let V := (Horizontal.lower g).comp π
  let H := edgeDescent D j
  let x := (P).overlapBasepoint () j
  let B := Path.Homotopic.Quotient.mk b
  have nat : B.map U ▷ (.mk (H.evalAt y)) = (.mk (H.evalAt x)) ▷ B.map V :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso H).naturality B
  have start : H.evalAt x=straightFiber D j := by apply Path.ext; funext t; rfl
  rw [start] at nat
  dsimp only
  rw [rootedRoute_class]
  simp only [rootedRoute,Path.map_trans,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,rev_trans,Path.Homotopic.Quotient.trans_assoc]
  let a := Path.Homotopic.Quotient.mk ((rootPath D j).map (Horizontal.upper g).continuous)
  let c := Path.Homotopic.Quotient.mk ((rootPath D j).map (Horizontal.lower g).continuous)
  change a ▷ (.mk (straightFiber D j)) ▷ c.symm = a ▷ B.map U ▷ (.mk (H.evalAt y)) ▷ (B.map V).symm ▷ c.symm
  rw [←Path.Homotopic.Quotient.trans_assoc (B.map U),nat]
  simp [Path.Homotopic.Quotient.trans_assoc]

theorem odd_rooted_letter (r : ℕ) :
    oddBridge r (.refl _) = toLoop ((Path.Homotopic.Quotient.mk (rootedRoute (oddRegions r) true)) ▷ (Path.Homotopic.Quotient.mk (Horizontal.lambda (2*r+1))).symm) := by
  apply toPathClass_injective
  rw [toPathClass_toLoop]
  simp only [oddBridge,physical,Based.equivalence_apply,toPathClass_mapBasedLoops,StarCover.stableLetter,
    toPathClass_toLoop,map_trans,map_rev,rev_refl,Path.Homotopic.Quotient.refl_trans]
  have pref : ((cover (oddRegions r)).connectingPath () (cover (oddRegions r)).preferred).map
      ((surfaceEquiv (2*r+1)).symm : C(wall (2*r+1),surface (2*r+1))) = .mk (Horizontal.lambda _) :=
    preferred_down (oddRegions r) (circle_preferred_point _)
  rw [rootedRoute_class (oddRegions r) true,pref]
  exact Path.Homotopic.Quotient.trans_refl _
end EmbeddedSurfaces.Geometry.Seed.PageCover
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.rootedRoute_class
#print axioms EmbeddedSurfaces.Geometry.Seed.PageCover.odd_rooted_letter
