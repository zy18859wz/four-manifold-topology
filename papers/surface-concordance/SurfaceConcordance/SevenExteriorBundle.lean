import SurfaceConcordance.SevenExteriorInputs

/-! Identify the kernel contributed by a locally trivial bundle on the seam.
Path connectedness of both total spaces, surjectivity from the seam into
the tube, and the normal-closure formula are conclusions. -/
noncomputable section
namespace SurfaceConcordance.Exterior
open Set Topology
open scoped Manifold ContDiff Classical
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u


section
variable {X S F : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace F]
  (π : C(X,S)) (triv : LocallyTrivial π F)

include triv in
theorem fiber_homeo (x : X) : Nonempty (↥(Fiber π x) ≃ₜ F) := by
  obtain ⟨U,hx,_,e,pr⟩ := triv (π x)
  let a : Fiber π x → ↥(π ⁻¹' U) := fun y => ⟨y.val,by
    change π y.val ∈ U
    rw [show π y.val = π x from y.property]
    exact hx⟩
  let b := fun t : F => ((⟨π x,hx⟩ : U),t)
  have ha : Continuous a := continuous_subtype_val.subtype_mk _
  have hb : Continuous b := continuous_const.prodMk continuous_id
  have onFiber (t : F) : (e.symm (b t)).val ∈ Fiber π x := by
    change π (e.symm (b t)).val = π x
    rw [← pr,e.apply_symm_apply]
  refine ⟨⟨⟨fun y => (e (a y)).2,fun t => ⟨_,onFiber t⟩,?_,?_⟩,
    (e.continuous.comp ha).snd,
    (continuous_subtype_val.comp (e.symm.continuous.comp hb)).subtype_mk _⟩⟩
  · intro y
    apply Subtype.ext
    have eq : b (e (a y)).2 = e (a y) := Prod.ext
      (Subtype.ext ((pr (a y)).trans (show π y.val = π x from y.property)).symm) rfl
    change (e.symm (b (e (a y)).2)).val = y.val
    rw [eq,e.symm_apply_apply]
  · intro t
    change (e (e.symm (b t))).2 = t
    rw [e.apply_symm_apply]

include triv in
theorem bundle_inj [PathConnectedSpace S] [ContractibleSpace F] (x : X) :
    Function.Injective (FundamentalGroup.map π x) := by
  haveI := (fiber_homeo π triv x).some.contractibleSpace
  apply (MonoidHom.ker_eq_bot_iff _).mp
  rw [(External.bundle_pi_one π triv x).2.2]
  apply le_bot_iff.mp
  rintro _ ⟨u,rfl⟩
  rw [Subsingleton.elim u 1,map_one]
  exact Subgroup.one_mem _

end

section
variable {W : Type u} [TopologicalSpace W] {S F L : Type*}
  [TopologicalSpace S] [PathConnectedSpace S] [TopologicalSpace F] [ContractibleSpace F]
  [TopologicalSpace L] [PathConnectedSpace L]
  (A B : Set W) (clA : IsClosed A) (clB : IsClosed B) (cov : A ∪ B = univ)
  (seam : Bicollar A B) [PathConnectedSpace A]
  (π : C(B,S)) (disks : LocallyTrivial π F)
  (circle : LocallyTrivial (π.comp (sharedRight A B)) L)
  (z : ↥(A ∩ B))

def meridian : C(↥(Fiber (π.comp (sharedRight A B)) z),A) :=
  (sharedLeft A B).comp (Sum.inclusion _)

local notation "P" => (FundamentalGroup.map (sharedLeft A B) z)
local notation "Q" => (FundamentalGroup.map (sharedRight A B) z)
local notation "R" => (FundamentalGroup.map π (sharedRight A B z))
local notation "LHS" => (FundamentalGroup.map (Sum.inclusion A) (sharedLeft A B z))
local notation "RHS" => (FundamentalGroup.map (Sum.inclusion B) (sharedRight A B z))
local notation "BD" => (π.comp (sharedRight A B))
local notation "M" => (FundamentalGroup.map (meridian A B π z) (inFiber BD z))

include disks circle in
theorem seam_map : Function.Surjective Q ∧
    (P '' ((Q).ker : Set _)) = Set.range M := by
  obtain ⟨_,onto,ker⟩ := External.bundle_pi_one BD circle z
  have inj := bundle_inj π disks (sharedRight A B z)
  have comp (t) : FundamentalGroup.map BD z t = R (Q t) := by
    apply CategoryTheory.End.ext
    exact Path.Homotopic.Quotient.map_comp
  constructor
  · intro b
    obtain ⟨t,h⟩ := onto (R b)
    exact ⟨t,inj ((comp t).symm.trans h)⟩
  · have kr : (Q).ker = (FundamentalGroup.map BD z).ker := by
      ext g
      rw [MonoidHom.mem_ker,MonoidHom.mem_ker,comp,← map_one R,inj.eq_iff]
    have mc (a) : M a = P (FundamentalGroup.map (Sum.inclusion (Fiber BD z)) (inFiber BD z) a) := by
      apply CategoryTheory.End.ext
      exact Path.Homotopic.Quotient.map_comp
    rw [kr,ker]
    ext y
    exact ⟨by rintro ⟨_,⟨u,rfl⟩,rfl⟩; exact ⟨u,mc u⟩,
      by rintro ⟨u,rfl⟩; exact ⟨_,⟨u,rfl⟩,(mc u).symm⟩⟩

include clA clB cov seam disks circle in
theorem meridian_kernel :
    Function.Surjective LHS ∧ (LHS).ker = Subgroup.normalClosure (Set.range M) := by
  haveI := (External.bundle_pi_one π disks (sharedRight A B z)).1
  haveI := (External.bundle_pi_one BD circle z).1
  have vk := External.vanKampen_bicollar A B clA clB cov seam z
  obtain ⟨onto,h⟩ := seam_map A B π disks circle z
  exact ⟨left_surjective P Q LHS RHS vk onto,
    (left_kernel P Q LHS RHS vk onto).trans (congrArg Subgroup.normalClosure h)⟩

include clA clB cov seam disks circle in
theorem meridian_criterion (kill : ∀ t, M t = 1) : Function.Bijective LHS := by
  obtain ⟨surj,ker⟩ := meridian_kernel A B clA clB cov seam π disks circle z
  refine ⟨(MonoidHom.ker_eq_bot_iff _).mp (ker.trans (le_bot_iff.mp ?_)),surj⟩
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨a,rfl⟩
  rw [kill]
  exact Subgroup.one_mem _

end
end SurfaceConcordance.Exterior
