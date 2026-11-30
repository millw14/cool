//! End-to-end test: runs build/vesting.so (compiled from Lean) inside LiteSVM, a real
//! Solana VM, and checks that it behaves the way the Lean theorems say it must.
//!
//! Run from the repo root:  cargo run --release --manifest-path svm-test/Cargo.toml

use {
    litesvm::{types::TransactionResult, LiteSVM},
    solana_account::Account,
    solana_address::{address, Address},
    solana_clock::Clock,
    solana_instruction::{account_meta::AccountMeta, Instruction},
    solana_keypair::Keypair,
    solana_message::Message,
    solana_signer::Signer,
    solana_transaction::Transaction,
    std::path::PathBuf,
};

const SYSTEM_PROGRAM_ID: Address = address!("11111111111111111111111111111111");
const CLOCK_ID: Address = address!("SysvarC1ock11111111111111111111111111111111");
const VESTING_SIZE: u64 = 72;

const TOTAL: u64 = 1_000_000_000; // 1 SOL
const START: u64 = 1_000; // slot
const DURATION: u64 = 1_000; // slots

fn create_account_ix(from: &Address, new: &Address, lamports: u64, space: u64, owner: &Address) -> Instruction {
    let mut data = Vec::with_capacity(52);
    data.extend_from_slice(&0u32.to_le_bytes()); // SystemInstruction::CreateAccount
    data.extend_from_slice(&lamports.to_le_bytes());
    data.extend_from_slice(&space.to_le_bytes());
    data.extend_from_slice(owner.as_ref());
    Instruction {
        program_id: SYSTEM_PROGRAM_ID,
        accounts: vec![AccountMeta::new(*from, true), AccountMeta::new(*new, true)],
        data,
    }
}

fn init_ix(program: &Address, vesting: &Address, beneficiary: &Address, total: u64, start: u64, duration: u64) -> Instruction {
    let mut data = vec![0u8];
    data.extend_from_slice(&total.to_le_bytes());
    data.extend_from_slice(&start.to_le_bytes());
    data.extend_from_slice(&duration.to_le_bytes());
    Instruction {
        program_id: *program,
        accounts: vec![AccountMeta::new(*vesting, true), AccountMeta::new_readonly(*beneficiary, false)],
        data,
    }
}

fn withdraw_ix(program: &Address, beneficiary: &Address, vesting: &Address, clock: &Address, amount: u64) -> Instruction {
    let mut data = vec![1u8];
    data.extend_from_slice(&amount.to_le_bytes());
    Instruction {
        program_id: *program,
        accounts: vec![
            AccountMeta::new(*beneficiary, true),
            AccountMeta::new(*vesting, false),
            AccountMeta::new_readonly(*clock, false),
        ],
        data,
    }
}

fn send(svm: &mut LiteSVM, payer: &Keypair, signers: &[&Keypair], ixs: &[Instruction]) -> TransactionResult {
    let msg = Message::new(ixs, Some(&payer.pubkey()));
    let mut all: Vec<&Keypair> = vec![payer];
    all.extend_from_slice(signers);
    let tx = Transaction::new(&all, msg, svm.latest_blockhash());
    let res = svm.send_transaction(tx);
    svm.expire_blockhash(); // so an identical retry is not dropped as a duplicate
    res
}

fn expect_ok(label: &str, res: TransactionResult) -> u64 {
    match res {
        Ok(meta) => {
            println!("  ok    {label:<52} {:>5} CUs", meta.compute_units_consumed);
            meta.compute_units_consumed
        }
        Err(e) => panic!("{label}: expected success, got {:?}\n{:#?}", e.err, e.meta.logs),
    }
}

fn expect_err(label: &str, res: TransactionResult, needle: &str) {
    match res {
        Ok(_) => panic!("{label}: expected failure ({needle}), but it succeeded"),
        Err(e) => {
            let got = format!("{:?}", e.err);
            assert!(got.contains(needle), "{label}: expected {needle}, got {got}");
            println!("  fail  {label:<52} {needle}");
        }
    }
}

fn set_slot(svm: &mut LiteSVM, slot: u64) {
    let mut clock = svm.get_sysvar::<Clock>();
    clock.slot = slot;
    svm.set_sysvar::<Clock>(&clock);
}

fn field(svm: &LiteSVM, acc: &Address, off: usize) -> u64 {
    let data = svm.get_account(acc).expect("account exists").data;
    u64::from_le_bytes(data[off..off + 8].try_into().unwrap())
}

fn lamports(svm: &LiteSVM, acc: &Address) -> u64 {
    svm.get_account(acc).map(|a| a.lamports).unwrap_or(0)
}

fn main() {
    let so_path = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../build/vesting.so");
    let so = std::fs::read(&so_path).unwrap_or_else(|e| {
        panic!("can't read {}: {e}\nbuild it first: ./scripts/build.sh", so_path.display())
    });

    let mut svm = LiteSVM::new();
    let program = Address::new_unique();
    svm.add_program(program, &so).expect("load vesting.so");

    let payer = Keypair::new();
    let beneficiary = Keypair::new();
    let attacker = Keypair::new();
    let vesting = Keypair::new();
    svm.airdrop(&payer.pubkey(), 10_000_000_000).unwrap();
    svm.airdrop(&beneficiary.pubkey(), 1_000_000).unwrap();
    svm.airdrop(&attacker.pubkey(), 1_000_000).unwrap();

    println!("vesting.so: {} bytes, sBPF v3, loaded into LiteSVM", so.len());
    println!("schedule: {TOTAL} lamports, linear from slot {START} over {DURATION} slots\n");

    // 1. Create the vesting account and initialize it, atomically.
    let rent = svm.minimum_balance_for_rent_exemption(VESTING_SIZE as usize);
    let cu_init = expect_ok(
        "create + initialize",
        send(
            &mut svm,
            &payer,
            &[&vesting],
            &[
                create_account_ix(&payer.pubkey(), &vesting.pubkey(), rent + TOTAL, VESTING_SIZE, &program),
                init_ix(&program, &vesting.pubkey(), &beneficiary.pubkey(), TOTAL, START, DURATION),
            ],
        ),
    );
    assert_eq!(field(&svm, &vesting.pubkey(), 0), 1, "status = active");
    assert_eq!(field(&svm, &vesting.pubkey(), 40), TOTAL);
    assert_eq!(field(&svm, &vesting.pubkey(), 64), 0, "nothing withdrawn yet");

    expect_err(
        "initialize again",
        send(&mut svm, &payer, &[&vesting], &[init_ix(&program, &vesting.pubkey(), &attacker.pubkey(), TOTAL, 0, 1)]),
        "AccountAlreadyInitialized",
    );

    let b0 = lamports(&svm, &beneficiary.pubkey());
    let withdraw = |svm: &mut LiteSVM, signer: &Keypair, clock: &Address, amount: u64| {
        send(svm, &payer, &[signer], &[withdraw_ix(&program, &signer.pubkey(), &vesting.pubkey(), clock, amount)])
    };

    // 2. Before the start slot nothing is available.
    set_slot(&mut svm, 500);
    expect_err("slot 500: withdraw 1 lamport", withdraw(&mut svm, &beneficiary, &CLOCK_ID, 1), "Custom(1)");

    // 3. A quarter of the way through, exactly a quarter is available.
    set_slot(&mut svm, 1_250);
    expect_err(
        "slot 1250: withdraw 250_000_001 (one too many)",
        withdraw(&mut svm, &beneficiary, &CLOCK_ID, 250_000_001),
        "Custom(1)",
    );
    let cu_withdraw = expect_ok("slot 1250: withdraw 250_000_000", withdraw(&mut svm, &beneficiary, &CLOCK_ID, 250_000_000));
    expect_err("slot 1250: withdraw 1 more", withdraw(&mut svm, &beneficiary, &CLOCK_ID, 1), "Custom(1)");

    // 4. Attacks.
    expect_err(
        "attacker signs as beneficiary",
        withdraw(&mut svm, &attacker, &CLOCK_ID, 1),
        "IllegalOwner",
    );
    let fake_clock = Address::new_unique();
    let mut fake_data = vec![0u8; 40];
    fake_data[0..8].copy_from_slice(&u64::MAX.to_le_bytes()); // "the end of time"
    svm.set_account(
        fake_clock,
        Account { lamports: 1_000_000, data: fake_data, owner: SYSTEM_PROGRAM_ID, ..Default::default() },
    )
    .unwrap();
    expect_err(
        "fake clock saying everything has vested",
        withdraw(&mut svm, &beneficiary, &fake_clock, 1),
        "UnsupportedSysvar",
    );
    let unsigned = send(
        &mut svm,
        &payer,
        &[],
        &[Instruction {
            program_id: program,
            accounts: vec![
                AccountMeta::new(beneficiary.pubkey(), false), // not a signer
                AccountMeta::new(vesting.pubkey(), false),
                AccountMeta::new_readonly(CLOCK_ID, false),
            ],
            data: [vec![1u8], 1u64.to_le_bytes().to_vec()].concat(),
        }],
    );
    expect_err("beneficiary did not sign", unsigned, "MissingRequiredSignature");

    // 5. More vests over time.
    set_slot(&mut svm, 1_600);
    expect_ok("slot 1600: withdraw 350_000_000 (total 60%)", withdraw(&mut svm, &beneficiary, &CLOCK_ID, 350_000_000));

    // 6. After the end, the rest is available, and then nothing more.
    set_slot(&mut svm, 5_000);
    expect_ok("slot 5000: withdraw the last 400_000_000", withdraw(&mut svm, &beneficiary, &CLOCK_ID, 400_000_000));
    expect_err("slot 5000: withdraw 1 more", withdraw(&mut svm, &beneficiary, &CLOCK_ID, 1), "Custom(1)");

    assert_eq!(field(&svm, &vesting.pubkey(), 64), TOTAL, "withdrawn == total");
    assert_eq!(lamports(&svm, &beneficiary.pubkey()) - b0, TOTAL, "beneficiary received exactly total");
    assert_eq!(lamports(&svm, &vesting.pubkey()), rent, "vault keeps only its rent reserve");

    println!("\nall checks passed  (initialize {cu_init} CUs incl. create_account, withdraw {cu_withdraw} CUs)");
}
