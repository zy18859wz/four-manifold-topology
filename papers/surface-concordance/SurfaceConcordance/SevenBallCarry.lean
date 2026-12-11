import SurfaceConcordance.SevenBallSimple

/-! The old ambient π₁ isomorphism on a retained region after attaching the actual punctured product of two spheres. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Stabilize
open Set Filter Topology Geometric Manifold Exterior Sum.Glue
open scoped Manifold ContDiff
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] sphereAtlas sphereManifold

open SurfaceConcordance.Sum Band.Family
variable {Z W Y : Type} [TopologicalSpace Z] [TopologicalSpace W] [TopologicalSpace Y]
    {D : Disks 4 Unit Z} {T : Disks 4 Unit Y} {ψ : Rim4 ≃ₜ Rim4}

/-- Turn a Unit-indexed attachment into a one-leaf star, keeping all
points of the original open exterior fixed. -/
theorem step_star (G : Six.Step W D T ψ) (eD : Extension D) :
    ∃ (A : Disks 4 (Fin 1) Z) (F : ClosedSum W A (P:=fun _ => Y) (fun _ => T) (fun _ => ψ)),
      Nonempty (Extension A) ∧ ∀ z, ∀ hz : z ∉ range (D.e ()),
        ∃ x : A.remains, x.val = z ∧ F.base x = G.base ⟨z,outside_remains D hz⟩ := by
  let C : Six.New (Six.empty Z) := ⟨D.e (),D.inj (),fun i => Fin.elim0 i⟩
  let F := Six.initial Z (P:=fun _ => Y) (fun _ => T) (fun _ => ψ)
  have h : Six.Aligned (P:=fun _ : Fin 1 => Y) (B:=fun _ => T) (φ:=fun _ => ψ)
      F (Homeomorph.refl Z) D C := fun _ => rfl
  let E : Extension C.more :=
    { chart := fun _ => eD.chart ()
      emb := fun _ => eD.emb ()
      disj := fun i j ne => (ne (by omega)).elim
      agrees := by
        intro i x
        rw [show i = 0 by omega]
        exact eD.agrees () x }
  refine ⟨C.more,h.join G,⟨E⟩,?_⟩
  intro z hz
  have m : z ∈ C.more.remains :=
    C.mem.mpr ⟨Six.empty_all _,fun y _ eq => hz ⟨y,eq⟩⟩
  exact ⟨⟨z,m⟩,rfl,rfl⟩

variable [ChartedSpace (Euc 4) Z] [ChartedSpace (Euc 4) W] [T2Space Z] [PathConnectedSpace Z]

/-- The isomorphism is pinned down on every loop in K, with a prescribed
basepoint identification. The disk need only be disjoint from K. -/
theorem old_loop_iso {T : Disks 4 Unit PairSpace} {i : Z → W}
    (G : Six.Step W D T ψ) (eD : Extension D) (eT : Extension T)
    (l : ExteriorMap D G.base i) (K : Set Z) (off : K ⊆ (range (D.e ()))ᶜ)
    {x : Z} {y : W} (mem : x ∈ K) (base : i x = y) :
    ∃ φ : FundamentalGroup Z x ≃* FundamentalGroup W y, CarriesLoops i K φ.toMonoidHom := by
  letI := round_connected
  obtain ⟨A,F,⟨E⟩,same⟩ := step_star G eD
  have recover (z) (hz : z ∈ K) : ∃ u : A.remains, u.val = z ∧ F.base u = i z := by
    obtain ⟨u,e,p⟩ := same z (off hz)
    exact ⟨u,e,p.trans (l _ (off hz)).1.symm⟩
  obtain ⟨o,ox,oy⟩ := recover x mem
  have c : ContinuousOn i K :=
    fun z hz => (l _ (off hz)).2.contMDiffAt.continuousAt.continuousWithinAt
  have result (w : W) (eq : F.base o = w) (ix : i x = w) :
      ∃ φ : FundamentalGroup Z x ≃* FundamentalGroup W w, CarriesLoops i K φ.toMonoidHom := by
    subst w
    obtain ⟨p⟩ := (inferInstance : Nonempty PairSpace)
    obtain ⟨L,M,pt,ac,left,_⟩ :=
      presentation_of_extensions (𝓡 4) F E (fun _ => eT) o x (fun _ => p)
    obtain ⟨h,j⟩ := left o
    have eqx : M.fillOld.j M.old.v = x := by
      rw [show M.old.v = ⟨F.base o,h⟩ from Subtype.ext pt]
      exact j.trans ox
    let b : Path x (M.fillOld.j M.old.v) := (Path.refl x).cast rfl eqx
    let R := {M with fillOld := {M.fillOld with access := b}}
    let φ := MulEquiv.ofBijective R.fillOld.into (old_bijective R (fun _ => pair_trivial p))
    refine ⟨φ,Six.carries_on K i c mem ix R pt ac rfl ?_⟩
    intro z hz
    obtain ⟨u,e,eu⟩ := recover z hz
    rw [← eu]
    obtain ⟨m,jm⟩ := left u
    exact ⟨m,jm.trans e⟩
  exact result y (oy.trans base) base

end SurfaceConcordance.GraphBuild.Stabilize
