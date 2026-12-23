#![windows_subsystem = "windows"]

fn main() {
    let open = std::env::args_os().nth(1).map(std::path::PathBuf::from).map(|p| std::path::absolute(&p).unwrap_or(p));
    if let Err(e) = easydbg::ui::run(open) {
        rfd::MessageDialog::new().set_title("EasyDbg").set_description(format!("EasyDbg could not open its window: {e}")).show();
    }
}
