(* Deserialize test inputs independently of the Clang and SANY translators.
   Every concrete output is compared before processing the next input. *)
open Model

let data = ref [||]
let offset = ref 0

let read () =
  let v = !data.(!offset) in
  incr offset;
  v

let integer () = int_of_string (read ())
let number () = Z.of_string (read ())
let flag () = match read () with "0" -> false | "1" -> true | _ -> failwith "flag"
let sequence f = List.init (integer ()) (fun _ -> f ())

let config () =
  let cfg_voters = number () in
  { cfg_voters; cfg_next = number () }

let hard () =
  let hard_term = number () in
  { hard_term; hard_vote = number () }

let ticket () =
  let tkt_incarnation = number () in
  let tkt_serial = number () in
  { tkt_incarnation; tkt_serial; tkt_first = number () }

let entry () =
  let entry_term = number () in
  let entry_type = number () in
  let entry_config = config () in
  { entry_term; entry_type; entry_config; entry_value = sequence number }

let snapshot () =
  if not (flag ()) then None else
  let snap_index = number () in
  let snap_term = number () in
  let snap_config = config () in
  let snap_config_index = number () in
  Some { snap_index; snap_term; snap_config; snap_config_index; snap_data = sequence number }

let message () =
  let msg_group = number () in
  let msg_from = number () in
  let msg_to = number () in
  let msg_type = number () in
  let msg_term = number () in
  let msg_seq = number () in
  let msg_index = number () in
  let msg_log_term = number () in
  let msg_commit = number () in
  let msg_batch = sequence entry in
  { msg_group; msg_from; msg_to; msg_type; msg_term; msg_seq; msg_index; msg_log_term;
    msg_commit; msg_batch; msg_checkpoint = snapshot () }

let write () =
  let io_id = ticket () in
  let io_type = number () in
  let io_state = hard () in
  let io_batch = sequence entry in
  let io_checkpoint = snapshot () in
  { io_id; io_type; io_state; io_batch; io_checkpoint; io_retain_suffix = flag () }

let options () =
  let opt_group = number () in
  let opt_self = number () in
  let opt_initial = number () in
  let opt_incarnation = number () in
  let opt_capacity = number () in
  let opt_window = number () in
  let opt_batch = number () in
  let opt_pipeline = number () in
  let opt_apply_budget = number () in
  let opt_snapshot_limit = number () in
  { opt_group; opt_self; opt_initial; opt_incarnation; opt_capacity; opt_window;
    opt_batch; opt_pipeline; opt_apply_budget; opt_snapshot_limit; opt_prefault = flag () }

let start () =
  let opts = options () in
  let recov_state = hard () in
  let recov_base = snapshot () in
  src_core_core opts { recov_state; recov_base; recov_suffix = sequence entry }

let event = function
  | 0 -> OnPump
  | 1 -> OnProposals { proposal_values = sequence (fun () -> sequence number) }
  | 2 -> OnExecuted { executed_through = number () }
  | 3 -> OnPreElection
  | 4 -> OnCampaign
  | 5 -> OnPulse
  | 6 -> OnReconfigure { change_voters = number () }
  | 7 -> OnReadRequest
  | 8 -> OnCheckpoint { checkpoint_value = snapshot () }
  | 9 -> OnAbortRead { abort_round = number () }
  | 10 -> OnMessage (message ())
  | 11 -> let done_id = ticket () in OnPersisted { done_id; done_success = flag () }
  | _ -> failwith "unknown event"

let check name expected actual = if expected <> actual then failwith name

let scalar name value =
  let expected = number () in
  if not (Z.equal expected value) then
    failwith (Printf.sprintf "%s (C++ %s, extracted %s)" name
      (Z.to_string expected) (Z.to_string value))

let effects out =
  check "messages" (sequence message) out.out_sends;
  check "write" (write ()) out.out_io;
  scalar "application start" out.out_apply.app_first;
  check "application batch" (sequence entry) out.out_apply.app_batch;
  check "restore" (snapshot ()) out.out_restore;
  scalar "read round" out.out_readable.rd_round;
  scalar "read barrier" out.out_readable.rd_index;
  check "reset timeout" (flag ()) out.out_reset_timeout

let state c =
  let p = src_core_inspect c in
  scalar "role" p.report_state;
  scalar "leader" p.report_leader;
  scalar "term" p.report_term;
  scalar "last" p.report_last;
  scalar "durable" p.report_durable;
  scalar "commit" p.report_commit;
  scalar "applied" p.report_applied;
  let base = p.report_snapshot in
  scalar "snapshot" base;
  check "configuration" (config ()) p.report_config;
  scalar "config index" p.report_config_index;
  check "barrier" (flag ()) p.report_barrier;
  check "checkpoint" (snapshot ()) (src_core_base c);
  check "limits" (options ()) (src_core_limits c);
  scalar "pending read" (src_core_read_round c);
  scalar "change target" (src_core_pending_change c);
  check "pre-election" (flag ()) (src_core_pre_electing c);
  let tip = src_core_last_position c in
  scalar "tail term" tip.pos_term.term_value;
  scalar "tail index" tip.pos_index.idx_value;
  check "campaign" (flag ()) (src_core_can_campaign c);
  check "writing" (flag ()) (src_core_writing c);
  check "idle" (flag ()) (src_core_idle c);
  let a = src_core_pending_application c in
  scalar "pending start" a.app_first;
  check "pending slots" (sequence entry) a.app_batch;
  scalar "pending last" (src_application_last a);
  for i = 0 to Z.to_int (Z.sub p.report_last base) do
    let index = Z.add base (Z.of_int i) in
    let (origin, cfg) = src_core_config_at c index Z.zero in
    scalar "position term" (src_core_term_at c index);
    scalar "position origin" origin;
    check "position voters" (config ()) cfg
  done;
  for i = 1 to 64 do
    scalar "match index" (src_core_match_index c (Z.of_int i))
  done;
  for j = 1 to Z.to_int (Z.sub p.report_last base) do
    let k = Z.add base (Z.of_int j) in
    check "log slot" [entry ()] (src_core_view c k Z.one)
  done

let replay path =
  let file = open_in path and instances = Hashtbl.create 16 and line = ref 0 in
  let counts = Array.make 13 0 in
  try
    while true do
      let row = input_line file in
      incr line;
      if String.starts_with ~prefix:"@ " row then (
        data := Array.of_list (String.split_on_char ' ' row);
        offset := 1;
        let instance = integer () in
        let code = integer () in
        counts.(code) <- counts.(code) + 1;
        let next =
          if code = 12 then (
            if Hashtbl.mem instances instance then failwith "reused instance";
            start ())
          else
            let c = Hashtbl.find instances instance in
            let ((next, out), status) = drive c (event code) in
            scalar "status" status;
            effects out;
            next in
        state next;
        check "trailing fields" (Array.length !data) !offset;
        Hashtbl.replace instances instance next)
    done
  with
  | End_of_file ->
      close_in file;
      Array.iter (fun n -> Printf.printf "%d " n) counts;
      print_newline ()
  | e ->
      Printf.eprintf "%s:%d, field %d, %s\n%!" path !line !offset (Printexc.to_string e);
      exit 1

let () = Array.iteri (fun i path -> if i > 0 then replay path) Sys.argv
