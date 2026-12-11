import SurfaceConcordance.BandSixStrip

/-! Transport the actual radially based cores and the dihedral detector
to any chosen surface basepoint, in particular a point away from all bands. -/
noncomputable section
namespace SurfaceConcordance.GraphBuild.Cyclic
open Band Topology Set CategoryTheory Separation
open Klein (Ann Mobius rim reflect)
open scoped Classical ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {S : Type} [TopologicalSpace S] {f : C(S,N)} {c : C(Cycle,S)}

variable {s : S} (H : oldCircle.Homotopy (f.comp c)) (η : Path s (c 0))

def viaBand (n : ℤ) : Path (f s) (centre n) :=
  ((Path.refl (f s)).trans (η.map f.continuous)).trans (radialNew H n)

def spatialCore (n : ℤ) : FundamentalGroup N (f s) :=
  basedLoop ((viaBand H η n).trans (centralTurn n)) (viaBand H η n)

theorem actual_basedCore (n : ℤ) (b : C(Mobius,N))
    (old : ∀ x, b (shrink x) = includedBand n x) (added : ∀ z, b (outer z) = H z) :
    Separation.basedCore (parametrization b) f s (spatialCore H η n) := by
  obtain ⟨r,g,e⟩ := strip_paths H n b old added
  let R := (radialNew H n).cast rfl e.symm
  let D := (centralTurn n).cast e.symm e.symm
  refine ⟨c 0,η,R,D,r,g,?_⟩
  let k := ((Path.refl (f s)).trans (η.map f.continuous)).trans R
  have proj : ∀ t, viaBand H η n t = k t :=
    trans_proj (ContinuousMap.id _) (l:=radialNew H n) (n:=R) (fun _ => rfl) (fun _ => rfl)
  exact loop_ext (u:=(viaBand H η n).trans (centralTurn n)) (v:=viaBand H η n)
    (a:=k.trans D) (b:=k) e (trans_proj (ContinuousMap.id _) proj (fun _ => rfl)) proj

abbrev arr {Y : Type*} [TopologicalSpace Y] {x y : Y} (p : Path x y) :=
  FundamentalGroupoid.fromPath ⟦p⟧

theorem arr_trans {x y z : N} (p : Path x y) (q : Path y z) :
    arr (p.trans q) = arr p ≫ arr q := rfl

theorem arr_symm {x y : N} (p : Path x y) : arr p.symm = inv (arr p) :=
  by rw [← Groupoid.inv_eq_inv]; rfl

theorem arr_id (x : N) : arr (Path.refl x) = 𝟙 _ := rfl

def carry : FundamentalGroup N (f s) →* FundamentalGroup N baseN where
  toFun g := .of ((arr (accessPath H) ≫ inv (arr (η.map f.continuous))) ≫ g.asHom ≫
      inv (arr (accessPath H) ≫ inv (arr (η.map f.continuous))))
  map_one' := by apply End.ext; simp
  map_mul' x y := by apply End.ext; simp [Category.assoc]

theorem carry_core (n : ℤ) : carry H η (spatialCore H η n) = coreN n := by
  rw [radial_cancellation H n]
  apply End.ext
  let k := (accessPath H).trans (radialNew H n)
  change (arr (accessPath H) ≫ inv (arr (η.map f.continuous))) ≫
      (arr ((viaBand H η n).trans (centralTurn n)) ≫ inv (arr (viaBand H η n))) ≫
      inv (arr (accessPath H) ≫ inv (arr (η.map f.continuous))) =
    arr (k.trans ((centralTurn n).trans k.symm))
  simp only [viaBand,k,arr_trans,arr_symm,arr_id,Category.id_comp,IsIso.inv_comp,IsIso.inv_inv,
    Category.assoc,IsIso.inv_hom_id_assoc]

theorem carry_sub (g) (hg : g ∈ baseGroup f s) :
    carry H η g ∈ surfaceImage f (c 0) (accessPath H) := by
  obtain ⟨z,rfl⟩ := hg
  rw [bare]
  refine ⟨.of (inv (arr η) ≫ z.asHom ≫ arr η),?_⟩
  apply End.ext
  change arr (accessPath H) ≫
      (FundamentalGroupoid.map f).map (inv (arr η) ≫ z.asHom ≫ arr η) ≫ inv (arr (accessPath H)) =
    (arr (accessPath H) ≫ inv (arr (η.map f.continuous))) ≫
      (FundamentalGroup.map f s z).asHom ≫
      inv (arr (accessPath H) ≫ inv (arr (η.map f.continuous)))
  rw [Functor.map_comp,Functor.map_inv,Functor.map_comp,IsIso.inv_comp,IsIso.inv_inv]
  simp only [Category.assoc]
  rfl

def spatialDetector := detector.comp (carry H η)

theorem spatial_reflection (n : ℤ) :
    spatialDetector H η (spatialCore H η n) = .sr (-n:ℤ) := by
  rw [spatialDetector,MonoidHom.comp_apply,carry_core,detector_core]

theorem spatial_kernel (ker : surfaceImage f (c 0) (accessPath H) ≤ detector.ker) :
    baseGroup f s ≤ (spatialDetector H η).ker := fun _ h => ker (carry_sub H η _ h)

theorem spatial_labels (ker : surfaceImage f (c 0) (accessPath H) ≤ detector.ker) :
    (∀ n, spatialCore H η n ∉ baseGroup f s) ∧
    Function.Injective fun n => label (baseGroup f s) (spatialCore H η n) := by
  have sub := spatial_kernel H η ker
  constructor
  · intro n hn
    have bad : spatialDetector H η (spatialCore H η n) = 1 := sub hn
    rw [spatial_reflection,DihedralGroup.one_def] at bad
    contradiction
  intro i j e
  have eq := GraphGroup.image_eq_of_label_eq (spatialDetector H η) sub e
  rw [spatial_reflection,spatial_reflection] at eq
  exact neg_injective (DihedralGroup.sr.inj eq)

end SurfaceConcordance.GraphBuild.Cyclic

