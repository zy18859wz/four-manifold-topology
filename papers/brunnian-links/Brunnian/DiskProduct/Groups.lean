module

public import Brunnian.DiskProduct.Projection

/-!
# The fundamental group of the boundary piece

The loop projection to X has a section. Its kernel in X × S¹ is exactly
the second factor. At a basepoint above B this second factor becomes
trivial in P by filling in the disk. Combining this with surjectivity
gives the desired isomorphism by the literal inclusion P → X × D².
-/

@[expose] public section
noncomputable section
namespace Brunnian.DiskProduct
open Function CategoryTheory FundamentalGroup

variable {X : Type} [TopologicalSpace X] {B : Set X} {x : X} {c : Circle}

def project (B : Set X) : C(P B,X) := ContinuousMap.fst.comp (boundary B)

theorem project_first (B : Set X) (g : FundamentalGroup (X × Circle) (x,c)) :
    map (project B) (first B (x,c)) (map (first B) (x,c) g) =
      map ContinuousMap.fst (x,c) g := by
  obtain ⟨p,rfl⟩ := represent g
  rfl

theorem vertical_trivial (hx : x ∈ B) (g : FundamentalGroup Circle c) :
    map (first B) (x,c) (map (fiber x) c g) = 1 := by
  obtain ⟨p,rfl⟩ := represent g
  let q : Path (first B (x,c)) (first B (x,c)) :=
    (p.map (fiber x).continuous).map (first B).continuous
  exact End.ext (Path.Homotopic.Quotient.eq.mpr
    (straight q (Path.refl _) (fun _ => rfl) (fun _ => Or.inl hx)))

theorem first_kernel (hx : x ∈ B) (c : Circle) :
    (map (first B) (x,c)).ker = (map (fiber x) c).range := by
  ext g
  constructor
  · intro h
    rw [← projection_kernel,MonoidHom.mem_ker,← project_first B,
      MonoidHom.mem_ker.mp h,map_one]
    rfl
  · rintro ⟨v,rfl⟩
    exact MonoidHom.mem_ker.mpr (vertical_trivial hx v)

theorem project_iso (hx : x ∈ B) (c : Circle) :
    Bijective (map (project B) (first B (x,c))) := by
  constructor
  · apply (injective_iff_map_eq_one _).mpr
    intro g hg
    obtain ⟨v,rfl⟩ := surjective_first B (x,c) g
    rw [project_first] at hg
    rw [← MonoidHom.mem_ker,first_kernel hx,← projection_kernel]
    exact MonoidHom.mem_ker.mpr hg
  · intro g
    exact ⟨map (first B) (x,c) (map (fix c) x g),
      (project_first _ _).trans (fixed_fst _ _)⟩

theorem boundary_iso (hx : x ∈ B) (c : Circle) :
    Bijective (map (boundary B) (first B (x,c))) := by
  let _ : ContractibleSpace Disk := disk_contractible
  apply (Bijective.of_comp_iff' (projection_iso x (edge c)) _).mp
  have h : map ContinuousMap.fst (x,edge c) ∘ map (boundary B) (first B (x,c)) =
      ⇑(map (project B) (first B (x,c))) := by
    funext g
    exact composite _ _ g
  rw [h]
  exact project_iso hx c

/-- The group sequence of the two actual inclusions, with no auxiliary
van Kampen or smoothness hypotheses. -/
theorem boundary_groups (hx : x ∈ B) (c : Circle) :
    Surjective (map (first B) (x,c)) ∧
    (map (first B) (x,c)).ker = (map (fiber x) c).range ∧
    Injective (map (fiber x) c) ∧
    Bijective (map (boundary B) (first B (x,c))) :=
  ⟨surjective_first _ _,first_kernel hx c,fiber_injective _ _,boundary_iso hx c⟩

end Brunnian.DiskProduct
