import DonorTables

/-! The selected protected copies form a fiber. Any supported rotation of
that fiber induces a genuine permutation of sheet labels. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {X S E G : Type*}

def chosen (pick : E → S) : Set S := Set.range pick

def fiber (root : X) (W : Set S) : Set (X × S) :=
  { y | y.1 = root ∧ y.2 ∈ W }

theorem selection_is_fiber {M : Set X} (root : X) (pick : M → S) :
    selected root pick = fiber root (chosen pick) := by
  ext y
  rcases y with ⟨x,s⟩
  constructor
  · rintro ⟨e, he⟩
    cases he
    exact ⟨rfl, ⟨e,rfl⟩⟩
  · rintro ⟨rfl, ⟨e,rfl⟩⟩
    exact ⟨e,rfl⟩

theorem preserves_of_support (e : Perm X) (A : Set X) (hf : ∀ x ∉ A, e x = x) :
    Preserves e A := by
  intro x
  constructor
  · intro h
    by_contra hn
    exact hn ((hf x hn) ▸ h)
  · intro h
    by_contra hn
    have he : e x = x := e.injective (hf (e x) hn)
    exact hn (he.symm ▸ h)

theorem inverse_fixes_outside (e : Perm X) (A : Set X) (hf : ∀ x ∉ A, e x = x) :
    ∀ x ∉ A, e.symm x = x :=
  fun x hx => (Equiv.symm_apply_eq e).mpr (hf x hx).symm

theorem fiber_image_root (root : X) (W : Set S) (R : Perm (X × S))
    (hf : ∀ x ∉ fiber root W, R x = x) (s : S) : (R (root,s)).1 = root := by
  by_cases hs : s ∈ W
  · exact ((preserves_of_support R _ hf (root,s)).2 ⟨rfl,hs⟩).1
  · rw [hf (root,s) (fun h => hs h.2)]

def fiberRotation (root : X) (W : Set S) (R : Perm (X × S))
    (hf : ∀ x ∉ fiber root W, R x = x) : Perm S where
  toFun s := (R (root,s)).2
  invFun s := (R.symm (root,s)).2
  left_inv s := by
    have h : (root,(R (root,s)).2) = R (root,s) :=
      Prod.ext (fiber_image_root root W R hf s).symm rfl
    exact congrArg Prod.snd ((congrArg R.symm h).trans (R.symm_apply_apply _))
  right_inv s := by
    have h : (root,(R.symm (root,s)).2) = R.symm (root,s) :=
      Prod.ext (fiber_image_root root W R.symm (inverse_fixes_outside R _ hf) s).symm rfl
    exact congrArg Prod.snd ((congrArg R h).trans (R.apply_symm_apply _))

theorem rotation_apply (root : X) (W : Set S) (R : Perm (X × S))
    (hf : ∀ x ∉ fiber root W, R x = x) (s : S) :
    R (root,s) = (root,fiberRotation root W R hf s) :=
  Prod.ext (fiber_image_root root W R hf s) rfl

theorem rotation_preserves (root : X) (W : Set S) (R : Perm (X × S))
    (hf : ∀ x ∉ fiber root W, R x = x) : Preserves (fiberRotation root W R hf) W := by
  intro s
  have h := preserves_of_support R (fiber root W) hf (root,s)
  rw [rotation_apply root W R hf] at h
  simpa [fiber] using h

def marksOn (A : G → Set X) (W : Set S) (g : G) : Set (X × S) :=
  { y | y.1 ∈ A g ∧ y.2 ∈ W }

def everySheet (σ : Perm S) : Perm (X × S) := (Equiv.refl X).prodCongr σ

theorem everySheet_preserves (σ : Perm S) (W : Set S) (hσ : Preserves σ W)
    (A : G → Set X) (g : G) : Preserves (everySheet (X := X) σ) (marksOn A W g) := by
  rintro ⟨x,s⟩
  change (x ∈ A g ∧ σ s ∈ W) ↔ (x ∈ A g ∧ s ∈ W)
  rw [hσ]

theorem restrict_preserves_of_inclusion (e : Perm X) {A C : Set X}
    (ha : Preserves e A) (hc : Preserves e C) : Preserves (restrictPerm e C hc) A := by
  intro x
  by_cases hx : x ∈ C
  · rw [restrict_mem e C hc hx, ha]
  · rw [restrict_not_mem e C hc hx]

theorem union_preserves {e : Perm X} {A B : Set X} (ha : Preserves e A)
    (hb : Preserves e B) : Preserves e (A ∪ B) := by
  intro x
  change (_ ∈ A ∨ _ ∈ B) ↔ _
  rw [ha, hb]
  rfl

noncomputable def closingMarking (q : G → Perm (X × S)) (A B : G → Set X)
    (W : Set S) (σ : Perm S) (hσ : Preserves σ W)
    (sep : ∀ g x, x ∈ A g → x ∉ B g) : Marking G (X × S) where
  original := q
  matching g := restrictPerm (everySheet σ) (marksOn A W g ∪ marksOn B W g)
    (union_preserves (everySheet_preserves σ W hσ A g) (everySheet_preserves σ W hσ B g))
  highTarget := marksOn A W
  highSource := marksOn B W
  targetPres g := restrict_preserves_of_inclusion (everySheet σ)
    (everySheet_preserves σ W hσ A g) _
  sourcePres g := restrict_preserves_of_inclusion (everySheet σ)
    (everySheet_preserves σ W hσ B g) _
  separated g x ha hb := sep g x.1 ha.1 hb.1

theorem closingMarking_on_mark (q : G → Perm (X × S)) (A B : G → Set X)
    (W : Set S) (σ : Perm S) (hσ : Preserves σ W)
    (sep : ∀ g x, x ∈ A g → x ∉ B g) (g : G) (x : X) (s : S)
    (hm : x ∈ A g ∨ x ∈ B g) (hs : s ∈ W) :
    (closingMarking q A B W σ hσ sep).matching g (x,s) = (x,σ s) := by
  simp only [closingMarking]
  rw [restrict_mem _ _ _ (show (x,s) ∈ marksOn A W g ∪ marksOn B W g from
      hm.elim (fun h => Or.inl ⟨h,hs⟩) (fun h => Or.inr ⟨h,hs⟩))]
  rfl

theorem closing_distinguished (q : G → Perm (X × S)) (A B : G → Set X)
    (g : G) (root : X) (W : Set S) (R : Perm (X × S))
    (hf : ∀ x ∉ fiber root W, R x = x) (sep : ∀ g x, x ∈ A g → x ∉ B g)
    (hA : A g = {root}) (hB : B g = ∅) :
    (closingMarking q A B W (fiberRotation root W R hf) (rotation_preserves root W R hf)
      sep).matching g = R := by
  apply Equiv.ext
  rintro ⟨x,s⟩
  by_cases h : (x,s) ∈ fiber root W
  · have hx : x = root := h.1
    subst x
    rw [rotation_apply root W R hf]
    exact closingMarking_on_mark q A B W _ _ sep g root s
      (Or.inl (by simp [hA])) h.2
  · rw [hf _ h]
    simp only [closingMarking]
    apply restrict_not_mem
    rintro (h1 | h2)
    · apply h
      exact ⟨by simpa [hA] using h1.1,h1.2⟩
    · have hn := h2.1
      rw [hB] at hn
      exact hn

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.closing_distinguished
