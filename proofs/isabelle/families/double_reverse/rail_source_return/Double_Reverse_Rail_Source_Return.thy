theory Double_Reverse_Rail_Source_Return
  imports Double_Reverse_Rail_Growing_Windows.Double_Reverse_Rail_Growing_Windows
begin

text \<open>The prefix and the cover travel together. Only stable right steps
need an unambiguous threshold bit from the leading window. The last window
in that direction retains both free exterior responses.\<close>

type_synonym rail_source_state = "nat list \<times> (nat \<Rightarrow> nat list list)"

definition rail_source_step where
  "rail_source_step cut count right grow (s :: rail_source_state) =
    (let x = fst s; b = snd s in
      if right then
        if grow then (1 # take (cut-1) (aperture_row x 0 True), rail_coupled_growing_bucket x b)
        else (aperture_row x (5 * threshold5_digit (hd (hd (b 0)))) True,
          rail_coupled_right_bucket count b)
      else (aperture_row x 0 False, rail_coupled_left_bucket x b))"

definition rail_source_feedback where
  "rail_source_feedback (s :: rail_source_state) \<longleftrightarrow>
    (\<forall>u \<in> set (snd s 0). threshold5_digit (hd u) = threshold5_digit (hd (hd (snd s 0))))"

lemma rail_source_transport:
  assumes pos: "0 < cut" "0 < count"
    and dec: "reflected_decimal w"
    and room: "cut + count + 4 < length w"
    and next_room: "cut + count + 4 < length (reflected_physical_word 2 w)"
    and size: "right \<Longrightarrow> length (reflected_physical_word 2 w) =
      (if grow then Suc (length w) else length w)"
    and feedback: "right \<Longrightarrow> \<not> grow \<Longrightarrow> rail_source_feedback s"
    and entry: "rail_coupled cut count (snd s) (fst s) (if right then w else rev w)"
  shows "rail_coupled cut count (snd (rail_source_step cut count right grow s))
      (fst (rail_source_step cut count right grow s))
      (if right then rev (reflected_physical_word 2 w) else reflected_physical_word 2 w)"
proof (cases right)
  case False
  have input: "rail_coupled cut count (snd s) (fst s) (rev w)" using entry False by simp
  note step = rail_coupled_left[OF dec pos less_imp_le[OF room] less_imp_le[OF next_room] input]
  show ?thesis using step by (simp add: rail_source_step_def Let_def False)
next
  case facing: True
  have input: "rail_coupled cut count (snd s) (fst s) w" using entry facing by simp
  show ?thesis
  proof (cases grow)
    case True
    have growth: "length (reflected_physical_word 2 w) = Suc (length w)"
      using size[OF facing] True by simp
    note step = rail_coupled_growing_right[OF dec pos less_imp_le[OF room] growth input]
    show ?thesis using step by (simp add: rail_source_step_def Let_def facing True)
  next
    case False
    have stable: "length (reflected_physical_word 2 w) = length w"
      using size[OF facing] False by simp
    have first: "seed37_five_window w cut \<in> set (snd s 0)"
      using input pos(2) unfolding rail_coupled_def by auto
    have bit: "threshold5_digit (hd (seed37_five_window w cut)) =
        threshold5_digit (hd (hd (snd s 0)))"
      using feedback[OF facing False] first unfolding rail_source_feedback_def by blast
    note step = rail_coupled_stable_right[OF dec pos(2) room stable input]
    show ?thesis using step by (simp add: rail_source_step_def Let_def facing False bit)
  qed
qed

text \<open>Keep each overlapping window once at its own position. The
deduplication applies only to alternatives inside one bucket. In particular
it cannot swap adjacent positions or remove an exterior response.\<close>

definition rail_source_compact :: "nat \<Rightarrow> rail_source_state \<Rightarrow> rail_source_state" where
  "rail_source_compact count s =
    (fst s, (!) (map (remdups \<circ> snd s) [0..<count]))"

lemma rail_source_compact_prefix:
  "fst (rail_source_compact count s) = fst s"
  by (simp add: rail_source_compact_def)

lemma rail_source_compact_image:
  assumes "i < count"
  shows "set (snd s i) \<subseteq> set (snd (rail_source_compact count s) i)"
  using assms by (simp add: rail_source_compact_def nth_map)

text \<open>A single source-derived lap suffices if its endpoint restores
the prefix and is covered by the entry buckets. At the wrap, the cover
can widen. No equality of traces or uniqueness of exterior digits is needed.\<close>

theorem rail_source_laps:
  fixes word :: "nat \<Rightarrow> nat list" and state :: "nat \<Rightarrow> rail_source_state"
    and right grow :: "nat \<Rightarrow> bool"
  assumes pos: "0 < cut" "0 < count" "0 < period"
    and physical: "\<And>n. word (Suc n) = reflected_physical_word 2 (word n)"
    and dec: "\<And>n. reflected_decimal (word n)"
    and room: "\<And>n. cut + count + 4 < length (word n)"
    and width: "\<And>n. right (n mod period) \<Longrightarrow> length (word (Suc n)) =
      (if grow (n mod period) then Suc (length (word n)) else length (word n))"
    and entry: "rail_coupled cut count (snd (state 0)) (fst (state 0))
      (if right 0 then word 0 else rev (word 0))"
    and flip: "\<And>j. j < period \<Longrightarrow> right (Suc j mod period) = (\<not> right j)"
    and feedback: "\<And>j. j < period \<Longrightarrow> right j \<Longrightarrow> \<not> grow j \<Longrightarrow>
      rail_source_feedback (state j)"
    and prefix: "\<And>j. j < period \<Longrightarrow> fst (state (Suc j)) =
      fst (rail_source_step cut count (right j) (grow j) (state j))"
    and image: "\<And>j i. j < period \<Longrightarrow> i < count \<Longrightarrow>
      set (snd (rail_source_step cut count (right j) (grow j) (state j)) i)
      \<subseteq> set (snd (state (Suc j)) i)"
    and wrap: "fst (state period) = fst (state 0)"
    and cover: "\<And>i. i < count \<Longrightarrow> set (snd (state period) i) \<subseteq> set (snd (state 0) i)"
  shows "rail_coupled cut count (snd (state (n mod period))) (fst (state (n mod period)))
    (if right (n mod period) then word n else rev (word n))"
proof (induction n)
  case 0
  show ?case using entry by simp
next
  case (Suc n)
  let ?j = "n mod period"
  let ?out = "if right ?j then rev (word (Suc n)) else word (Suc n)"
  have bound: "?j < period" by (rule mod_less_divisor[OF pos(3)])
  have fit: "cut + count + 4 < length (reflected_physical_word 2 (word n))"
    using room[of "Suc n"] by (simp only: physical)
  have size: "right ?j \<Longrightarrow> length (reflected_physical_word 2 (word n)) =
      (if grow ?j then Suc (length (word n)) else length (word n))"
    using width[of n] by (simp only: physical)
  let ?next = "rail_source_step cut count (right ?j) (grow ?j) (state ?j)"
  have exact: "rail_coupled cut count (snd ?next) (fst ?next) ?out"
    unfolding physical
    by (rule rail_source_transport[OF pos(1) pos(2) dec room fit size feedback[OF bound] Suc.IH])
  have step: "rail_coupled cut count (snd (state (Suc ?j))) (fst (state (Suc ?j))) ?out"
    unfolding prefix[OF bound]
    by (rule rail_coupled_enlarge[OF exact], rule image[OF bound], assumption)
  have lifted: "rail_coupled cut count (snd (state (Suc ?j mod period)))
      (fst (state (Suc ?j mod period))) ?out"
  proof (cases "Suc ?j = period")
    case True
    have last: "rail_coupled cut count (snd (state period)) (fst (state 0)) ?out"
      using step by (simp only: True wrap)
    show ?thesis using rail_coupled_enlarge[OF last cover] by (simp only: True mod_self)
  next
    case False
    have lt: "Suc ?j < period" using bound False by arith
    show ?thesis using step by (simp only: mod_less[OF lt])
  qed
  have succ: "Suc n mod period = Suc ?j mod period" by (metis mod_Suc_eq)
  show ?case using lifted by (simp only: succ flip[OF bound], simp split: if_splits)
qed

ML \<open>
  val checked = @{thms rail_source_transport rail_source_compact_prefix
    rail_source_compact_image rail_source_laps};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted source window transport";
\<close>

end
