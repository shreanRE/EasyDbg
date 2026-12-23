//! What EasyDbg remembers: general settings, and your names, notes, breakpoints
//! and changes for each program. Stored in %LOCALAPPDATA%\EasyDbg.

use crate::engine::Breakpoint;
use crate::patch::Patch;
use crate::pe::Image;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::path::PathBuf;

#[derive(Clone, Default, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Project {
    pub names: BTreeMap<u32, String>,
    pub notes: BTreeMap<u32, String>,
    pub breakpoints: Vec<Breakpoint>,
    pub patches: Vec<Patch>,
}

#[derive(Clone, PartialEq, Serialize, Deserialize)]
pub struct Recent {
    pub path: PathBuf,
    pub args: String,
}

#[derive(Clone, PartialEq, Serialize, Deserialize)]
#[serde(default)]
pub struct Settings {
    pub recent: Vec<Recent>,
    pub dark: bool,
    pub explain: bool,
    pub c_code: bool,
    /// How much of the code area the C pane takes.
    pub c_share: f32,
    pub advanced: bool,
    pub stop_at_main: bool,
    pub enter_windows_code: bool,
    pub stop_on_handled_errors: bool,
    pub zoom: f32,
}

impl Default for Settings {
    fn default() -> Self {
        Settings { recent: vec![], dark: true, explain: true, c_code: true, c_share: 0.5, advanced: false, stop_at_main: true, enter_windows_code: false, stop_on_handled_errors: false, zoom: 1.0 }
    }
}

fn dir() -> PathBuf {
    if let Some(d) = std::env::var_os("EASYDBG_DATA") {
        return PathBuf::from(d);
    }
    PathBuf::from(std::env::var_os("LOCALAPPDATA").unwrap_or_else(|| ".".into())).join("EasyDbg")
}

fn write(path: PathBuf, text: String) {
    if let Some(d) = path.parent() {
        let _ = std::fs::create_dir_all(d);
    }
    // Write next to the target first so a crash can't leave half a file.
    let tmp = path.with_extension("tmp");
    if std::fs::write(&tmp, text).is_ok() {
        let _ = std::fs::rename(&tmp, &path);
    }
}

impl Settings {
    pub fn load() -> Settings {
        std::fs::read_to_string(dir().join("settings.json")).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default()
    }
    pub fn save(&self) {
        write(dir().join("settings.json"), serde_json::to_string_pretty(self).unwrap());
    }
    pub fn remember(&mut self, path: &std::path::Path, args: &str) {
        self.recent.retain(|r| r.path != path);
        self.recent.insert(0, Recent { path: path.to_path_buf(), args: args.into() });
        self.recent.truncate(8);
    }
}

impl Project {
    fn file(img: &Image) -> PathBuf {
        dir().join("projects").join(format!("{}-{:016x}.json", img.file_name(), img.file_hash))
    }
    pub fn load(img: &Image) -> Project {
        std::fs::read_to_string(Self::file(img)).ok().and_then(|t| serde_json::from_str(&t).ok()).unwrap_or_default()
    }
    pub fn save(&self, img: &Image) {
        write(Self::file(img), serde_json::to_string_pretty(self).unwrap());
    }
}
