pub type Span = logos::Span; // the compiler's own start..end type

#[derive(Debug)]
pub enum Severity { // enum is multiple choice: a value of one of the options listed
    Error,
    Warning,
}

#[derive(Debug)]
pub struct Diagnostic { // error report box
    pub severity: Severity, //warning or error
    pub message: String, // message: the main text, type String
    pub span:  Span, // span: where the error is in the code, type Span
    pub labels: Vec<(Span, String)>, // labels: extra notes, type Vec<(Span, String)>
    pub suggestion: Option<String>, // suggestion: an optional "help" text, type Option<String>
}

impl Diagnostic {
    //shortcut that creates a new report. No notes or help for now.
    pub fn error( message: &str, span: Span) -> Diagnostic {
        Diagnostic {
            severity: Severity::Error,
            message: message.to_string(),
            span: span, 
            labels: Vec::new(),
            suggestion: None,
        }
    }

    pub fn warning( message: &str, span: Span) -> Diagnostic {
        Diagnostic {
            severity: Severity::Warning,
            message: message.to_string(),
            span: span,
            labels: Vec::new(),
            suggestion: None,
        }
    }

    //Adds note text and gives back the report.
    pub fn with_label(mut self, span: Span, text: &str) ->
    Diagnostic {
        self.labels.push((span, text.to_string()));
        self
    }

    pub fn with_suggestion(mut self, text: &str) -> Diagnostic {
        self.suggestion = Some(text.to_string());
        self
    }

    //Formats the report to nice text. Changes color of "error" to red.
    pub fn render(&self, source: &str, filename: &str, color: bool) -> String {
        let mut out = String::new();
                let kind = match self.severity {
            Severity::Error => "error",
            Severity::Warning => "warning",
        };
            let kind = if color {
            let code = match self.severity {
                Severity::Error => "\x1b[1;31m",   // bold red
                Severity::Warning => "\x1b[1;33m", // bold yellow
            };
            format!("{}{}\x1b[0m", code, kind) // colour on, word, reset
        } else {
            kind.to_string()
        };
        out.push_str(&format!("{}: {}\n", kind, self.message));

        let (line, col) = line_column(source, self.span.start);
        out.push_str(&format!(" --> {}:{}:{}\n", filename, line, col));
                let line_text = source.lines().nth(line - 1).unwrap_or("");
        let pad = " ".repeat(line.to_string().len());
        out.push_str(&format!("{} |\n", pad));
        out.push_str(&format!("{} | {}\n", line, line_text));
        let room = line_text.len().saturating_sub(col - 1); // characters left on the line after the error starts
        let width = (self.span.end - self.span.start).min(room).max(1);
        out.push_str(&format!("{} | {}{}\n", pad, " ".repeat(col-1), "^".repeat(width)));
                for (label_span, label_text) in &self.labels {
            let (l_line, l_col) = line_column(source, label_span.start);
            let l_text = source.lines().nth(l_line - 1).unwrap_or("");
            let l_room = l_text.len().saturating_sub(l_col - 1);
            let l_width = (label_span.end - label_span.start).min(l_room).max(1);
        out.push_str(&format!("{} | {}\n", l_line, l_text));
        out.push_str(&format!("{} | {}{} {}\n", pad, " ".repeat(l_col-1), "-".repeat(l_width), label_text));
        }

        if let Some(help) = &self.suggestion {
            out.push_str(&format!("{} = help: {}\n", pad, help));
        }
        out
    }
}

pub fn line_column(source: &str, pos: usize) -> (usize, usize) {
    let mut line = 1;  // we are going to start on line 1
    let mut line_start = 0; // position where current line begins

    for (i, ch) in source.char_indices() {
        if i >=pos {
            break; //reached the errror position so stop

        }
        if ch == '\n' {
            line += 1; //next line
            line_start = i+1; // new line starts right after the newline
        }
    }
    (line, pos - line_start + 1)
}