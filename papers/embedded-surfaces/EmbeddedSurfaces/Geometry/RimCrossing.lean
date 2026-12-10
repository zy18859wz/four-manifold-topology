import EmbeddedSurfaces.Geometry.RimMeridian
import EmbeddedSurfaces.Topology.LongitudeInsertion

/-! The framed parallel crossing a long arc. The framing is supplied by a
genuine tubular product chart. Its longitude can have any framing number. -/

noncomputable section
open Set Function Topology Manifold ContinuousMap CategoryTheory
open scoped Manifold ContDiff

namespace EmbeddedSurfaces.Geometry.Rim
open OAI.AlgebraicTopology.VanKampen RimIncidence

variable {k : LongArc} (s : Cutoff k)

/-- Smooth framed tubular coordinates along the long arc. The unit normal
circle has radius d on the two straight ends. No linking condition is imposed. -/
structure FramedTube (s : Cutoff k) where
  tube : PartialDiffeomorph sliceModel sliceModel Slice Slice ∞
  domain : tube.source = univ ×ˢ Metric.ball (0 : ℂ) 2
  center : ∀ u, tube (u,0) = k.arc u
  ends : ∀ u, s.d ≤ |u| → ∀ z, ‖z‖ < 2 → tube (u,z) = (u,s.d • z)

namespace FramedTube
variable {s} (T : FramedTube s)

private theorem inTube (u : ℝ) {z : ℂ} (hz : ‖z‖ < 2) : (u,z) ∈ T.tube.source := by
  rw [T.domain]; exact ⟨mem_univ _, by simpa [Metric.mem_ball] using hz⟩

/-- Every nonzero point in a normal disk of the tube lies off the entire
knotted arc, using global injectivity of the tubular coordinates. -/
theorem avoids_arc (u : ℝ) {z : ℂ} (hn : z ≠ 0) (hz : ‖z‖ < 2) :
    T.tube (u,z) ∉ range k.arc := by
  rintro ⟨v,hv⟩
  rw [← T.center v] at hv
  have he := T.tube.toPartialEquiv.injOn (T.inTube v (z := 0) (by norm_num)) (T.inTube u hz) hv
  exact hn (congrArg (fun b : Slice => b.2) he).symm

end FramedTube

namespace Cutoff

/-- A circle in the overlap, at a specified longitudinal parameter. Its
normal radius d is larger than the cutoff at every point. -/
def rimCircle (u : ℝ) : C(Circle,RimShell.Shell s.radius) :=
  ⟨fun z => ⟨(u, s.d • (z:ℂ)), smul_ne_zero s.hd.ne' (Circle.coe_ne_zero z), by
      simpa [Prod.norm_def,norm_smul,Real.norm_eq_abs,abs_of_pos s.hd] using
        s.hr.trans_le (le_max_right ‖u‖ s.d)⟩, by apply Continuous.subtype_mk; fun_prop⟩

private def segment (u v : ℝ) (t : unitInterval) := (1 - t.val) * u + t.val * v

/-- Traverse the old crossing at large radius in the shell, with the same
endpoints at all angles as the corresponding framed parallel. -/
def sweepShell (u v : ℝ) : (s.rimCircle u).Homotopy (s.rimCircle v) where
  toFun p := s.rimCircle (segment u v p.1) p.2
  continuous_toFun := by apply Continuous.subtype_mk; dsimp [rimCircle,segment]; fun_prop
  map_zero_left z := by simp [segment]
  map_one_left z := by simp [segment]

/-- The circle based at the right-hand end is also a generator of all loop
classes of the overlap in the slice. -/
def endEquiv : HomotopyEquiv Circle (RimShell.Shell s.radius) where
  toFun := s.rimCircle s.d
  invFun := s.shellCore.invFun
  left_inv := by
    have hh : (s.rimCircle s.d).Homotopic s.shellCore.toFun := ⟨(s.sweepShell 0 s.d).symm⟩
    exact ((Homotopic.refl _).comp hh).trans s.shellCore.left_inv
  right_inv := by
    have hh : (s.rimCircle s.d).Homotopic s.shellCore.toFun := ⟨(s.sweepShell 0 s.d).symm⟩
    exact (hh.comp (Homotopic.refl _)).trans s.shellCore.right_inv

end Cutoff

namespace FramedTube
variable {s} (T : FramedTube s)

/-- Moving once along the knotted tube at every normal angle. -/
def sweepNew : (s.shellInclusion.comp (s.rimCircle (-s.d))).Homotopy
      (s.shellInclusion.comp (s.rimCircle s.d)) where
  toFun p := ⟨T.tube (Cutoff.segment (-s.d) s.d p.1,(p.2:ℂ)),
    T.avoids_arc _ p.2.coe_ne_zero (by simp)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply T.tube.contMDiffOn_toFun.continuousOn.comp_continuous
    · dsimp [Cutoff.segment]; fun_prop
    · intro p; exact T.inTube _ (by simp)
  map_zero_left z := by
    apply Subtype.ext
    change T.tube (Cutoff.segment (-s.d) s.d 0,(z:ℂ)) = (-s.d, s.d • (z:ℂ))
    simpa [Cutoff.segment] using T.ends (-s.d) (by simp [abs_of_pos s.hd]) (z:ℂ) (by simp)
  map_one_left z := by
    apply Subtype.ext
    change T.tube (Cutoff.segment (-s.d) s.d 1,(z:ℂ)) = (s.d, s.d • (z:ℂ))
    simpa [Cutoff.segment] using T.ends s.d (by simp [abs_of_pos s.hd]) (z:ℂ) (by simp)

/-- Both endpoints live literally in the same outside shell. -/
def outsideCrossing (z : Circle) := (s.sweepShell (-s.d) s.d).evalAt z

def oldCrossing (z : Circle) := (outsideCrossing (s := s) z).map s.shellInclusion.continuous

def newCrossing (z : Circle) := T.sweepNew.evalAt z

/-- The framed longitude at the far endpoint follows the shell closing path
back to the start of the crossing, then traverses the actual framed parallel. -/
def framedLongitude (z : Circle) : Loops (Cutoff.SliceExterior k) (s.shellInclusion (s.rimCircle s.d z)) :=
  toLoop (.mk ((oldCrossing (s := s) z).symm.trans (T.newCrossing z)))

theorem crossing_positive (z : Circle) :
    Path.Homotopic.Quotient.mk (T.newCrossing z) =
      (Path.Homotopic.Quotient.mk (oldCrossing (s := s) z)).trans (toPathClass (T.framedLongitude z)) := by
  simp only [framedLongitude, toPathClass_toLoop, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  simp

private theorem square {U V : Type} [TopologicalSpace U] [TopologicalSpace V] {f g : C(U,V)}
    (H : f.Homotopy g) {z : U} (p : Arrow z z) :
    (p.map f).trans (.mk (H.evalAt z)) = (Path.Homotopic.Quotient.mk (H.evalAt z)).trans (p.map g) := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.map_trans_evalAt H p)

theorem reverse_eq_inv {Z : Type} [TopologicalSpace Z] {x y : Z} (p : Arrow x y) :
    p.symm = inv (show FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk y from p) := by
  rw [← Groupoid.inv_eq_inv]
  induction p using Path.Homotopic.Quotient.ind with | mk p => rfl

private theorem cancel_square {Y : Type} [TopologicalSpace Y] {x y : FundamentalGroupoid Y}
    (p q : x ⟶ y) (l : x ⟶ x) (r : y ⟶ y) (hp : l ≫ p = p ≫ r) (hq : l ≫ q = q ≫ r) :
    (inv p ≫ q) ≫ r = r ≫ inv p ≫ q := by
  have hh := congrArg (fun w => inv p ≫ w ≫ inv p) hp
  simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id, IsIso.inv_hom_id_assoc] at hh
  rw [Category.assoc, ← hq, ← Category.assoc, hh, Category.assoc]

/-- Two cylinder maps with the same boundary circles determine a based
longitude. It commutes with the boundary group if the ending boundary
parameterization is a homotopy equivalence onto the attaching region. -/
private theorem commute_sweeps {D E Y : Type} [TopologicalSpace D] [TopologicalSpace E]
    [TopologicalSpace Y] {f : C(D,E)} (g : HomotopyEquiv D E) (i : C(E,Y))
    (old : f.Homotopy g.toFun) (new_ : (i.comp f).Homotopy (i.comp g.toFun))
    (z : D) (a : Loops E (g z)) :
    Commute (toLoop (.mk (((old.evalAt z).map i.continuous).symm.trans (new_.evalAt z))))
      (onLoops i _ a) := by
  obtain ⟨b,rfl⟩ := (loopEquiv g z).surjective a
  let O := (ContinuousMap.Homotopy.refl i).comp old
  let P := Path.Homotopic.Quotient.mk ((old.evalAt z).map i.continuous)
  let Q := Path.Homotopic.Quotient.mk (new_.evalAt z)
  let L := (toPathClass b).map (i.comp f)
  let R := (toPathClass b).map (i.comp g.toFun)
  have hh := @cancel_square Y _ (.mk _) (.mk _) P Q L R
    (square O (toPathClass b)) (square new_ (toPathClass b))
  have hr : toPathClass (onLoops i _ (loopEquiv g z b)) = R := by
    change toPathClass (onLoops i _ (onLoops g.toFun z b)) = R
    rw [← onLoops_comp]
    rfl
  change _ * _ = _ * _
  apply toPathClass_injective
  rw [toPathClass_mul, toPathClass_mul, hr]
  simp only [toPathClass_toLoop, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [reverse_eq_inv]
  exact hh

/-- Each loop in the slice of the attaching region centralizes the framed
longitude. -/
theorem shell_commutes (z : Circle) (a : Loops (RimShell.Shell s.radius) (s.rimCircle s.d z)) :
    Commute (T.framedLongitude z) (onLoops s.shellInclusion _ a) :=
  commute_sweeps s.endEquiv s.shellInclusion (s.sweepShell (-s.d) s.d) T.sweepNew z a

/-- Untwisted crossings as cylinder maps on the full two-torus, including
the external circle along the surgery curve. -/
def overlapInclusion := (ContinuousMap.id Circle).prodMap s.shellInclusion

def oldTorus := (ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)).prodMap
  (s.sweepShell (-s.d) s.d)

def newTorus := (ContinuousMap.Homotopy.refl (ContinuousMap.id Circle)).prodMap T.sweepNew

def observedLongitude (z : Circle × Circle) :=
  toLoop (.mk ((((oldTorus (s := s)).evalAt z).map
    (overlapInclusion (s := s)).continuous).symm.trans (T.newTorus.evalAt z)))

/-- Connector independence in the *full* attaching region follows from its
torus parameterization; connectors may vary in either angular direction. -/
theorem overlap_commutes (z : Circle × Circle)
    (a : Loops (Circle × RimShell.Shell s.radius) (z.1,s.rimCircle s.d z.2)) :
    Commute (T.observedLongitude z) (onLoops (overlapInclusion (s := s)) _ a) :=
  commute_sweeps ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr s.endEquiv) (overlapInclusion (s := s))
    (oldTorus (s := s)) T.newTorus z a

open LongitudeInsertion

abbrev endPoint (z : Circle × Circle) : Circle × RimShell.Shell s.radius :=
  (z.1,s.rimCircle s.d z.2)

abbrev startPoint (z : Circle × Circle) : Circle × RimShell.Shell s.radius :=
  (z.1,s.rimCircle (-s.d) z.2)

abbrev Y (k : LongArc) := Circle × Cutoff.SliceExterior k

def oldClass (z : Circle × Circle) :
    Arrow (overlapInclusion (s := s) (startPoint (s := s) z))
      (overlapInclusion (s := s) (endPoint (s := s) z)) :=
  (.mk ((oldTorus (s := s)).evalAt z) : Arrow _ _).map (overlapInclusion (s := s))

def newClass (z : Circle × Circle) :
    Arrow (overlapInclusion (s := s) (startPoint (s := s) z))
      (overlapInclusion (s := s) (endPoint (s := s) z)) :=
  .mk (T.newTorus.evalAt z)

theorem class_longitude (z : Circle × Circle) :
    toPathClass (T.observedLongitude z) = (oldClass (s := s) z).symm.trans (T.newClass z) := by
  rfl

/-- Move the framed longitude to the common basepoint by a specified shell
connector from the right endpoint. -/
def longitudeAt {q : Circle × RimShell.Shell s.radius} (z : Circle × Circle)
    (r : Arrow (endPoint (s := s) z) q) :
    Arrow (overlapInclusion (s := s) q) (overlapInclusion (s := s) q) :=
  @based (Y k) _ (.mk _) (.mk _) (inv (show FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _ from
    r.map (overlapInclusion (s := s)))) (toPathClass (T.observedLongitude z))

private theorem rebase {Z : Type} [TopologicalSpace Z] {x y : FundamentalGroupoid Z}
    (r b : x ⟶ y) (l : x ⟶ x) (h : (b ≫ inv r) ≫ l = l ≫ (b ≫ inv r)) :
    based b (based (inv r) l) = l := by
  simpa [based, Category.assoc] using congrArg (fun v => v ≫ r ≫ inv b) h

theorem connector_independent {q : Circle × RimShell.Shell s.radius} (z : Circle × Circle)
    (r b : Arrow (endPoint (s := s) z) q) :
    @based (Y k) _ (.mk _) (.mk _) (b.map (overlapInclusion (s := s))) (T.longitudeAt z r) =
      toPathClass (T.observedLongitude z) := by
  let i := overlapInclusion (s := s)
  have hh := congrArg toPathClass (T.overlap_commutes z (toLoop (b.trans r.symm))).eq.symm
  apply rebase (r.map i) (b.map i)
  change ((b.trans r.symm).map i).trans _ = (toPathClass (T.observedLongitude z)).trans
    ((b.trans r.symm).map i) at hh
  rw [OAI.AlgebraicTopology.VanKampen.map_trans, OAI.AlgebraicTopology.VanKampen.map_rev] at hh
  rw [reverse_eq_inv] at hh
  exact hh

/-- The positive crossing insertion for any connector in the actual attaching
region, for the longitude determined by the tubular framing. -/
theorem positive_insertion {q : Circle × RimShell.Shell s.radius} (z : Circle × Circle)
    (r b : Arrow (endPoint (s := s) z) q) :
    T.newClass z = (oldClass (s := s) z).trans
      (@based (Y k) _ (.mk _) (.mk _) (b.map (overlapInclusion (s := s))) (T.longitudeAt z r)) := by
  rw [T.connector_independent, T.class_longitude]
  simp

/-- For a reversed crossing, the connector starts at the left endpoint. The
inverse is taken after transporting the very same framed longitude. -/
theorem negative_insertion {q : Circle × RimShell.Shell s.radius} (z : Circle × Circle)
    (r : Arrow (endPoint (s := s) z) q) (b : Arrow (startPoint (s := s) z) q) :
    (T.newClass z).symm = (oldClass (s := s) z).symm.trans
      (@based (Y k) _ (.mk _) (.mk _) (b.map (overlapInclusion (s := s))) (T.longitudeAt z r).symm) := by
  let p : Arrow (startPoint (s := s) z) (endPoint (s := s) z) := .mk ((oldTorus (s := s)).evalAt z)
  let i := overlapInclusion (s := s)
  have he := T.positive_insertion z r (p.symm.trans b)
  rw [reverse_eq_inv (T.newClass z), reverse_eq_inv (oldClass (s := s) z),
    reverse_eq_inv (T.longitudeAt z r), he]
  refine (@reverse_crossing (Y k) _ (.mk _) (.mk _) (.mk _) (oldClass (s := s) z)
      ((p.symm.trans b).map i) (T.longitudeAt z r)).trans ?_
  have hcancel : (oldClass (s := s) z).trans ((p.symm.trans b).map i) = b.map i := by
    rw [OAI.AlgebraicTopology.VanKampen.map_trans, OAI.AlgebraicTopology.VanKampen.map_rev]
    change (p.map i).trans ((p.map i).symm.trans (b.map i)) = b.map i
    simp
  exact congrArg (fun g => inv (show FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _ from oldClass (s := s) z) ≫
      (@based (Y k) _ (.mk _) (.mk _) g (inv (show FundamentalGroupoid.mk _ ⟶ FundamentalGroupoid.mk _ from T.longitudeAt z r)))) hcancel

end FramedTube
end EmbeddedSurfaces.Geometry.Rim
