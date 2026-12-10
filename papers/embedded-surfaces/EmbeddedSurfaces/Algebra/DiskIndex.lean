import EmbeddedSurfaces.Algebra.SurgeryDiagrams
import Mathlib.Data.List.FinRange

/-! One-point extension of an indexed common-edge amalgam. The empty index
family retains the edge group, so the same recurrence includes the first
disk of the geometric construction. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace EmbeddedSurfaces.DiskIndex
open Monoid Amalgam
universe u
variable {I C : Type u} {K : I → Type u} [Group C] [∀ i, Group (K i)] (φ : ∀ i, C →* K i)
abbrev edges (l : List I) (j : {j // j ∈ l}) := φ j.val
abbrev Ambient (l : List I) := PushoutI (edges φ l)
abbrev base (l : List I) : C →* Ambient φ l := PushoutI.base (edges φ l)
abbrev vertex {l : List I} (j : I) (h : j ∈ l) : K j →* Ambient φ l := PushoutI.of (φ := edges φ l) ⟨j,h⟩

private theorem ext {l : List I} {D : Type*} [Group D] {a b : Ambient φ l →* D}
    (H : ∀ j (h : j ∈ l) (x : K j), a (vertex φ j h x) = b (vertex φ j h x))
    (B : ∀ c, a (base φ l c) = b (base φ l c)) : a = b :=
  PushoutI.hom_ext (fun ⟨j,h⟩ => MonoidHom.ext (H j h)) (MonoidHom.ext B)

def empty : C ≃* Ambient φ [] := by
  let f : Ambient φ [] →* C := PushoutI.lift (fun j => False.elim (List.not_mem_nil j.property)) (MonoidHom.id C)
    (fun j => False.elim (List.not_mem_nil j.property))
  have idn : (base φ []).comp f = MonoidHom.id _ := ext φ (fun j h => False.elim (List.not_mem_nil h))
    (fun c => by simp [f,base])
  exact { base φ [] with invFun := f, left_inv := fun x => by simp [f,base],
                         right_inv := DFunLike.congr_fun idn }

theorem empty_apply (c : C) : empty φ c = base φ [] c := rfl

variable (l : List I) (i : I)
private abbrev oldVertex (j : {j // j ∈ l}) : K j →* Ambient φ (l++[i]) :=
  vertex φ j (List.mem_append_left _ j.property)
private abbrev newVertex : K i →* Ambient φ (l++[i]) := vertex φ i (by simp)

private def includeOld : Ambient φ l →* Ambient φ (l++[i]) :=
  PushoutI.lift (oldVertex φ l i) (base φ _) (fun _ => PushoutI.of_comp_eq_base _)

private def join : GroupPushout (base φ l) (φ i) →* Ambient φ (l++[i]) :=
  Amalgam.lift _ _ (includeOld φ l i) (newVertex φ l i) (by
    ext c
    simp only [MonoidHom.comp_apply,includeOld,base,PushoutI.lift_base]
    exact (PushoutI.of_apply_eq_base (edges φ (l++[i])) ⟨i,by simp⟩ c).symm)

private def branch (j : {j // j ∈ l++[i]}) : K j →* GroupPushout (base φ l) (φ i) := by
  classical
  exact if h : j.val = i then cast (congrArg (fun q => K q →* GroupPushout (base φ l) (φ i)) h.symm) (right (base φ l) (φ i))
  else (left (base φ l) (φ i)).comp (vertex φ j (by simpa [List.mem_append, h] using j.property))

private theorem branch_old {j : I} (h : j ∈ l) (hi : i ∉ l) :
    branch φ l i ⟨j,List.mem_append_left _ h⟩ = (left _ _).comp (vertex φ j h) := by
  have hn : j ≠ i := fun e => hi (e ▸ h)
  classical simp [branch,hn]

private theorem branch_new : branch φ l i ⟨i,by simp⟩ = right _ _ := by classical simp [branch]

private def divide : Ambient φ (l++[i]) →* GroupPushout (base φ l) (φ i) :=
  PushoutI.lift (branch φ l i) ((left _ _).comp (base φ l)) (by
    rintro ⟨j,hj⟩
    by_cases e : j=i
    · subst j; rw [branch_new]; exact MonoidHom.ext fun c => (edge_identification _ _ c).symm
    · have h : j ∈ l := by simpa [List.mem_append,e] using hj
      classical simp only [branch,dite_eq_right e]
      exact MonoidHom.ext fun c => congrArg (left _ _) (PushoutI.of_apply_eq_base (edges φ l) ⟨j,h⟩ c))

private theorem old_base (c : C) : includeOld φ l i (base φ l c) = base φ (l++[i]) c  := by simp [includeOld,base]
private theorem join_left (x : Ambient φ l) : join φ l i (left _ _ x) = includeOld φ l i x := by simp [join]
private theorem join_right (x : K i) : join φ l i (right _ _ x) = newVertex φ l i x := by simp [join,newVertex]
private theorem divide_base (c : C) : divide φ l i (base φ _ c) = left _ _ (base φ l c)  := by simp [divide,base]
private theorem divide_vertex {j : I} (h : j ∈ l++[i]) (x : K j) :
    divide φ l i (vertex φ j h x) = branch φ l i ⟨j,h⟩ x := by simp [divide,vertex]
private theorem old_vertex {j : I} (h : j ∈ l) (x : K j) :
    includeOld φ l i (vertex φ j h x) = oldVertex φ l i ⟨j,h⟩ x := by simp [includeOld,vertex]

def attach (hi : i ∉ l) : GroupPushout (base φ l) (φ i) ≃* Ambient φ (l++[i]) := by
  have old : (divide φ l i).comp (includeOld φ l i) = left _ _ := by
    apply ext φ
    · intro j h x; simp only [MonoidHom.comp_apply]
      rw [old_vertex]; exact (divide_vertex φ l i _ x).trans (DFunLike.congr_fun (branch_old φ l i h hi) x)
    · intro c; simp only [MonoidHom.comp_apply]; rw [old_base,divide_base]
  have leftInv : (divide φ l i).comp (join φ l i) = MonoidHom.id _ := by
    apply PushoutI.hom_ext_nonempty; rintro (_|_) <;> apply MonoidHom.ext <;> intro x
    · change divide φ l i (join φ l i (left _ _ x)) = _
      rw [join_left]; exact DFunLike.congr_fun old x
    · change divide φ l i (join φ l i (right _ _ x)) = _
      rw [join_right]; exact (divide_vertex φ l i _ x).trans (DFunLike.congr_fun (branch_new φ l i) x)
  have rightInv : (join φ l i).comp (divide φ l i) = MonoidHom.id _ := by
    apply ext φ
    · intro j h x; simp only [MonoidHom.comp_apply,MonoidHom.id_apply]
      rw [divide_vertex]; by_cases e : j=i
      · subst j; rw [branch_new,join_right]
      · have hj : j ∈ l := by simpa [List.mem_append,e] using h
        rw [branch_old φ l i hj hi,MonoidHom.comp_apply,join_left,old_vertex]
    · intro c; simp only [MonoidHom.comp_apply,MonoidHom.id_apply]; rw [divide_base,join_left,old_base]
  exact { join φ l i with invFun := divide φ l i, left_inv := DFunLike.congr_fun leftInv,
                                          right_inv := DFunLike.congr_fun rightInv }

theorem attach_left_base (hi : i ∉ l) (c : C) :
    attach φ l i hi (left _ _ (base φ l c)) = base φ (l++[i]) c :=
  (join_left φ l i _).trans (old_base φ l i c)

theorem attach_right (hi : i ∉ l) (x : K i) :
    attach φ l i hi (right _ _ x) = vertex φ i (by simp) x := join_right φ l i x

theorem attach_left_vertex (hi : i ∉ l) {j : I} (hj : j ∈ l) (x : K j) :
    attach φ l i hi (left _ _ (vertex φ j hj x)) = vertex φ j (List.mem_append_left _ hj) x :=
  (join_left φ l i _).trans (old_vertex φ l i hj x)

section Final
variable {g : ℕ} {G : Fin g → Type} {A : Type} [Group A] [∀ j, Group (G j)] (ψ : ∀ j, A →* G j)
local notation "full" => List.finRange g
private def forward : Ambient ψ full →* PushoutI ψ :=
  PushoutI.lift (fun j => PushoutI.of (φ:=ψ) j.val) (PushoutI.base ψ) (fun _ => PushoutI.of_comp_eq_base _)
private def backward : PushoutI ψ →* Ambient ψ full :=
  PushoutI.lift (fun j => vertex ψ j (List.mem_finRange j)) (base ψ full) (fun _ => PushoutI.of_comp_eq_base _)

def all : Ambient ψ full ≃* PushoutI ψ := by
  have a : (backward ψ).comp (forward ψ) = MonoidHom.id _ := by
    apply ext ψ <;> intros <;> simp [forward,backward,base,vertex]
  have b : (forward ψ).comp (backward ψ) = MonoidHom.id _ := by
    apply PushoutI.hom_ext
    · intro j; ext x; simp [forward,backward,vertex]
    · ext x; simp [forward,backward,base]
  exact { forward ψ with invFun := backward ψ,left_inv := DFunLike.congr_fun a,right_inv := DFunLike.congr_fun b }

theorem all_base (x : A) : all ψ (base ψ full x) = PushoutI.base ψ x  := by simp [all,forward,base]
theorem all_vertex (i : Fin g) (x : G i) :
    all ψ (vertex ψ i (List.mem_finRange i) x) = PushoutI.of (φ:=ψ) i x := by simp [all,forward,vertex]
end Final
end EmbeddedSurfaces.DiskIndex
