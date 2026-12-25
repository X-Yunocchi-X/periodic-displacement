import PoolTables

/-! Product of genuine local packet groups, its exact image on the donor
portal set, and incorporation of an original degree-one protected chart. -/
namespace RecurrenceFormal.SignedSewing

open Equiv

variable {B G X D : Type*} {p : G → Perm X} {a b : B → G → Set X}
variable {A C : G → Set X} {H : B → Type*} [∀ k, Group (H k)]

theorem patchPerm_mul (S : B → Set X) (f g : B → Perm X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hf : ∀ i, Preserves (f i) (S i)) (hg : ∀ i, Preserves (g i) (S i))
    (hfg : ∀ i, Preserves (f i * g i) (S i)) :
    patchPerm S (fun i => f i * g i) disj hfg = patchPerm S f disj hf * patchPerm S g disj hg := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hx
    rw [patchPerm_on _ _ _ _ hi]
    simp only [Perm.mul_apply]
    rw [patchPerm_on _ _ _ _ hi, patchPerm_on _ _ _ _ ((hg i x).2 hi)]
  · change patchFunction S (fun i => f i * g i) x =
      patchFunction S f (patchFunction S g x)
    rw [patchFunction_off _ _ hx, patchFunction_off _ _ hx, patchFunction_off _ _ hx]

theorem patchPerm_one (S : B → Set X)
    (disj : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hp : ∀ i, Preserves (1 : Perm X) (S i)) :
    patchPerm S (fun _ => 1) disj hp = 1 := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : ∃ i, x ∈ S i
  · obtain ⟨i,hi⟩ := hx
    exact patchPerm_on S (fun _ => 1) disj hp hi
  · exact patchFunction_off S (fun _ => 1) hx

variable (act : ∀ k, H k →* (G → Perm X))
variable (hA : ∀ k u g, Preserves (act k u g) (a k g))
variable (hB : ∀ k u g, Preserves (act k u g) (b k g))
variable (sep : ∀ k g x, x ∈ a k g → x ∉ b k g)
variable (disj : ∀ g k l x, x ∈ a k g ∪ b k g → x ∈ a l g ∪ b l g → k = l)

noncomputable def poolAction (u : ∀ k, H k) : Marking G X :=
  poolMarking p a b (fun k => act k (u k)) (fun k => hA k (u k)) (fun k => hB k (u k)) sep disj

theorem poolAction_on (u : ∀ k, H k) (k : B) (g : G) (x : X)
    (hx : x ∈ a k g ∪ b k g) :
    (poolAction (p := p) act hA hB sep disj u).matching g x = act k (u k) g x :=
  poolMarking_on p a b _ _ _ sep disj k g x hx

theorem poolAction_off (u : ∀ k, H k) (g : G) (x : X)
    (hx : ¬∃ k, x ∈ a k g ∪ b k g) :
    (poolAction (p := p) act hA hB sep disj u).matching g x = x :=
  patchFunction_off (fun k => a k g ∪ b k g) (fun k => act k (u k) g) hx

theorem poolAction_mul (u v : ∀ k, H k) (g : G) :
    (poolAction (p := p) act hA hB sep disj (u*v)).matching g =
      (poolAction (p := p) act hA hB sep disj u).matching g *
      (poolAction (p := p) act hA hB sep disj v).matching g := by
  classical
  apply Equiv.ext
  intro x
  simp only [Perm.mul_apply]
  by_cases hx : ∃ k, x ∈ a k g ∪ b k g
  · obtain ⟨k,hk⟩ := hx
    rw [poolAction_on (p := p) act hA hB sep disj (u*v) k g x hk,
      poolAction_on (p := p) act hA hB sep disj v k g x hk,
      poolAction_on (p := p) act hA hB sep disj u k g _ ((union_preserves (hA k (v k) g) (hB k (v k) g) x).2 hk)]
    have h : act k ((u*v) k) g = act k (u k) g * act k (v k) g :=
      congrArg (fun f : G → Perm X => f g) ((act k).map_mul (u k) (v k))
    exact congrArg (fun f : Perm X => f x) h
  · rw [poolAction_off (p := p) act hA hB sep disj (u*v) g x hx,
      poolAction_off (p := p) act hA hB sep disj v g x hx,
      poolAction_off (p := p) act hA hB sep disj u g x hx]

theorem poolAction_one (g : G) :
    (poolAction (p := p) act hA hB sep disj (1 : ∀ k, H k)).matching g = 1 := by
  classical
  apply Equiv.ext
  intro x
  by_cases hx : ∃ k, x ∈ a k g ∪ b k g
  · obtain ⟨k,hk⟩ := hx
    rw [poolAction_on (p := p) act hA hB sep disj (1 : ∀ k, H k) k g x hk]
    have h : act k ((1 : ∀ k, H k) k) g = 1 :=
      congrArg (fun e : G → Perm X => e g) ((act k).map_one)
    rw [h]
  · exact poolAction_off (p := p) act hA hB sep disj (1 : ∀ k, H k) g x hx

noncomputable def portalAction (tg : G) : (∀ k, H k) →* Perm (allMarks a tg) where
  toFun u := ((poolAction (p := p) act hA hB sep disj u).matching tg).subtypePerm
    (fun x => ((poolAction (p := p) act hA hB sep disj u).targetPres tg x).symm)
  map_one' := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun e : Perm X => e x.val) (poolAction_one (p := p) act hA hB sep disj tg)
  map_mul' u v := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    exact congrArg (fun e : Perm X => e x.val) (poolAction_mul (p := p) act hA hB sep disj u v tg)

variable {w : D → Nat → Letter G} {n : D → Nat} {tg : G} {root : X}

def protected_from_disjoint_pool
    (T : ∀ d, IndexedPacket p A C (w d) (n d))
    (hDisj : ∀ d k x, affected p A C (w d) (n d) x → ¬affected p (a k) (b k) (w d) (n d) x)
    (d : D) : ProtectedTable p (allMarks a) (allMarks b) A C (w d) (n d) where
  table := (T d).table
  entryMarked := (T d).entryMarked
  disjointCells := by
    intro x hx i hi
    constructor
    · rintro ⟨k,hk⟩
      exact hDisj d k x hx ⟨i,hi,Or.inl hk⟩
    · rintro ⟨k,hk⟩
      exact hDisj d k x hx ⟨i,hi,Or.inr hk⟩

theorem cleanPortal_of_pool
    (T : ∀ d k, IndexedPacket p (a k) (b k) (w d) (n d))
    (hT : ∀ d, CellDisjoint p a b (w d) (n d))
    (hComp : ∀ (d : D) (k : B) (u : H k), CompatibleTable
      (localMarking p (a k) (b k) (act k u) (hA k u) (hB k u) (sep k)) (w d) (n d) (T d k).table)
    (hDonor : ∀ k, b k tg = ∅)
    (rootTable : ∀ d, IndexedPacket p A C (w d) (n d))
    (hRoot : ∀ d k x, affected p A C (w d) (n d) x → ¬affected p (a k) (b k) (w d) (n d) x)
    (hRootSep : ∀ g x, x ∈ A g → x ∉ C g)
    (hDegreeOne : A tg = {root}) (hRootPositive : C tg = ∅) :
    Nonempty (CleanPortalTables p w n tg (allMarks a) (allMarks b) A C
      (portalAction (p := p) act hA hB sep disj tg).range root) := by
  classical
  let P := poolAction (p := p) act hA hB sep disj (1 : ∀ k, H k)
  refine ⟨⟨P.separated, ?_, hRootSep, hDegreeOne, hRootPositive,
    (fun d => poolRaw (T d) (hT d)), protected_from_disjoint_pool rootTable hRoot, ?_⟩⟩
  · ext x
    constructor
    · rintro ⟨k,hk⟩
      rw [hDonor k] at hk
      exact hk
    · simp
  · intro h hh
    obtain ⟨u, rfl⟩ := hh
    let M := poolAction (p := p) act hA hB sep disj u
    refine ⟨M.matching, M.targetPres, M.sourcePres, ?_, ?_⟩
    · intro e
      rfl
    · intro d
      exact pool_compatible (fun k => act k (u k)) (fun k => hA k (u k))
        (fun k => hB k (u k)) sep disj (T d) (hT d) (fun k => hComp d k (u k))

end RecurrenceFormal.SignedSewing

#print axioms RecurrenceFormal.SignedSewing.portalAction
#print axioms RecurrenceFormal.SignedSewing.cleanPortal_of_pool
