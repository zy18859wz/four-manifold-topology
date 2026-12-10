import EmbeddedSurfaces.Algebra.SurgeryDiagrams

/-! If the parallel is trivial, the external circle is killed by the edge
relations, leaving an ordinary amalgamation over the single meridian. -/
noncomputable section
namespace EmbeddedSurfaces.DiskReduction
open Amalgam
abbrev Zc := Multiplicative ℤ
variable {G K : Type u} [Group G] [Group K] (l : Zc × Zc →* G) (m : K)
  (hz : ∀ z, l (1,z) = 1)

def first := l.comp (MonoidHom.inl Zc Zc)
abbrev New := GroupPushout l (RimSurgery.knotEdge m)
abbrev Disk := GroupPushout (first l) (zpowersHom K m)

include hz in
private theorem split_edge (x : Zc × Zc) : l x = first l x.1 := by
  have h : x = (x.1,1) * (1,x.2) := by simp
  calc
    l x = l ((x.1,1) * (1,x.2)) := congrArg l h
    _ = first l x.1 := by rw [map_mul, hz, mul_one]; rfl

include hz in
private theorem external_killed (z : Zc) : right l (RimSurgery.knotEdge m) (1,z) = 1 := by
  have he := (edge_identification l (RimSurgery.knotEdge m) (1,z)).symm
  rw [hz, map_one] at he
  simpa [RimSurgery.knotEdge] using he

def toDisk : New l m →* Disk l m :=
  lift _ _ (left _ _) ((right _ _).comp (MonoidHom.fst K Zc)) (MonoidHom.ext fun z => by
    change left _ _ (l z) = right _ _ (m ^ z.1.toAdd)
    rw [split_edge l hz z]
    exact edge_identification _ _ z.1)

def fromDisk : Disk l m →* New l m :=
  lift _ _ (left _ _) ((right _ _).comp (MonoidHom.inl K Zc)) (MonoidHom.ext fun z => by
    exact edge_identification _ _ (z,1))

def equivalence : New l m ≃* Disk l m := by
  let f := toDisk l m hz
  let g := fromDisk l m
  have gf : g.comp f = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change g (f (left _ _ x)) = left _ _ x; simp [f,g,toDisk,fromDisk]
    | true =>
      ext x
      change g (f (right _ _ x)) = right _ _ x
      obtain ⟨a,z⟩ := x
      simp only [f,g,toDisk,fromDisk,lift_right,MonoidHom.comp_apply,
        MonoidHom.inl_apply]
      change right l (RimSurgery.knotEdge m) (a,1) = right l (RimSurgery.knotEdge m) (a,z)
      have he : (a,z) = (a,1) * (1,z) := by simp
      conv_rhs => rw [he, map_mul, external_killed l m hz, mul_one]
  have fg : f.comp g = MonoidHom.id _ := by
    apply Monoid.PushoutI.hom_ext_nonempty
    intro i
    cases i with
    | false => ext x; change f (g (left _ _ x)) = left _ _ x; simp [f,g,toDisk,fromDisk]
    | true => ext x; change f (g (right _ _ x)) = right _ _ x; simp [f,g,toDisk,fromDisk]
  exact {f with invFun := g, left_inv := DFunLike.congr_fun gf, right_inv := DFunLike.congr_fun fg}

end EmbeddedSurfaces.DiskReduction
