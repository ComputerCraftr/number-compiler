theory Five_Reverse_Wake_Acquired_Block
  imports Five_Reverse_Physical_Interior_Readout.Five_Reverse_Wake_Mover_Source
begin

theorem five_wake_acquired_physical_block:
  fixes w extra out acquired produced suffix :: "nat list" and p k h m a b u v j :: nat
  assumes phase: "p < 6" and dec: "reflected_decimal w" and clear: "1 \<le> h"
    and source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ acquired @ suffix"
    and response: "five_wake_scan 7 0 extra = (out,(a,b))"
    and acquired: "five_wake_scan a b acquired = (produced,(u,v))"
    and demand: "j < length acquired"
    and visible: "produced \<noteq> []" "last produced \<noteq> 0"
  shows "five_wake_scan 7 0 (extra @ acquired) = (out @ produced,(u,v))"
    "w ! (length (five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ extra) + j) = acquired ! j"
    "acquired ! j < 10"
    "five_point_two_word w ! (length (five_wake_issued ((p+1) mod 6)
      (k+(if p=5 then 1 else 0)) h @ concat (replicate m five_wake_clear_supplier) @
      [2,9] @ out) + j) = produced ! j"
    "five_point_two_word w ! (length (five_wake_issued ((p+1) mod 6)
      (k+(if p=5 then 1 else 0)) h @ concat (replicate m five_wake_clear_supplier) @
      [2,9] @ out) + j) =
        5 * (five_stage_digit (if j=0 then b else acquired ! (j-1)) (acquired ! j) mod 2) +
          five_stage_digit (if j=0 then a else if j=1 then b else acquired ! (j-2))
            (if j=0 then b else acquired ! (j-1)) div 2"
    "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) =
      five_wake_trim p"
proof -
  let ?input = "five_wake_issued p k h @ concat (replicate (Suc m) five_wake_clear_supplier) @ extra"
  let ?output = "five_wake_issued ((p+1) mod 6) (k+(if p=5 then 1 else 0)) h @
      concat (replicate m five_wake_clear_supplier) @ [2,9] @ out"
  have scan: "five_wake_scan 7 0 (extra @ acquired) = (out @ produced,(u,v))"
    by (simp only: five_wake_scan_append response acquired Let_def fst_conv snd_conv)
  show "five_wake_scan 7 0 (extra @ acquired) = (out @ produced,(u,v))" by (rule scan)
  have source_shape: "w = ?input @ (acquired @ suffix)"
    using source by (simp only: append_assoc)
  show "w ! (length ?input + j) = acquired ! j"
    using source_shape demand by (simp add: nth_append)
  have acquired_dec: "reflected_decimal acquired" using dec source by simp
  show "acquired ! j < 10" using acquired_dec demand by (simp add: list_all_length)
  have produced_length: "length produced = length acquired"
    using five_wake_scan_length[of a b acquired] acquired by simp
  have produced_bound: "j < length produced" using demand produced_length by simp
  have combined_source: "w = five_wake_issued p k h @
      concat (replicate (Suc m) five_wake_clear_supplier) @ (extra @ acquired) @ suffix"
    using source by (simp only: append_assoc)
  have nonempty: "out @ produced \<noteq> []" using visible(1) by simp
  have final: "last (out @ produced) \<noteq> 0" using visible by simp
  obtain tail where emitted: "five_point_two_word w = ?output @ produced @ tail"
    using five_wake_supplier_scanned_extension[OF phase dec clear combined_source scan nonempty final]
    by (auto simp only: append_assoc)
  have output_digit: "five_point_two_word w ! (length ?output + j) = produced ! j"
    using emitted produced_bound by (simp add: nth_append)
  show "five_point_two_word w ! (length ?output + j) = produced ! j" by (rule output_digit)
  have stencil: "produced ! j =
      five_point_stencil (if j=0 then a else if j=1 then b else acquired ! (j-2))
        (if j=0 then b else acquired ! (j-1)) (acquired ! j)"
    using five_wake_scan_digit[OF demand, where a=a and b=b] acquired by simp
  show "five_point_two_word w ! (length ?output + j) =
        5 * (five_stage_digit (if j=0 then b else acquired ! (j-1)) (acquired ! j) mod 2) +
          five_stage_digit (if j=0 then a else if j=1 then b else acquired ! (j-2))
            (if j=0 then b else acquired ! (j-1)) div 2"
    using output_digit stencil by (simp only: five_point_stencil_stage_join)
  have issued: "w = five_wake_issued p k h @
      (concat (replicate (Suc m) five_wake_clear_supplier) @ extra @ acquired @ suffix)"
    using source by (simp only: append_assoc)
  show "five_point_trim (reflected_padded_source w 0) (reflected_padded_source w 1) =
      five_wake_trim p"
    using five_wake_issued_border_trim[OF phase issued] by blast
qed

ML \<open>
  val checked = @{thms five_wake_acquired_physical_block};
  val _ = if null (Thm_Deps.all_oracles checked) andalso not (Thm_Deps.has_skip_proof checked)
    then () else error "Untrusted acquired wake block";
\<close>

end
